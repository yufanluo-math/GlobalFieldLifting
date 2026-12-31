module

public import NewProof.GradedImage

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Comparing matrix terms across two actual quotient rings of different
heights. All equalities in the common quotient refer to the same ideal. -/
noncomputable section
namespace NewProof.Graded
open Matrix
variable {R ι : Type*} [CommRing R] {m h j : ℕ}

abbrev trunc (I : Ideal R) (m : ℕ) := R ⧸ I ^ m
abbrev proj (I : Ideal R) (m : ℕ) : R →+* trunc I m := Ideal.Quotient.mk _
abbrev red (I : Ideal R) (hjm : j ≤ m) : trunc I m →+* trunc I j :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right hjm)
abbrev res (I : Ideal R) (hm : 1 ≤ m) : trunc I m →+* R ⧸ I :=
  Ideal.Quotient.factor (Ideal.pow_le_self (Nat.ne_zero_of_lt hm))
abbrev layerIdeal (I : Ideal R) (m : ℕ) := I.map (proj I m)

theorem layer_nilpotent (I : Ideal R) (m : ℕ) : IsNilpotent (layerIdeal I m) := by
  refine ⟨m,?_⟩
  rw [layerIdeal,← Ideal.map_pow]
  exact Ideal.map_quotient_self (I ^ m)

theorem layer_kernel (I : Ideal R) (hm : 1 ≤ m) : RingHom.ker (res I hm) = layerIdeal I m := by
  apply SetLike.ext
  intro x
  rw [layerIdeal,Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · intro hx
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨x,Ideal.Quotient.eq_zero_iff_mem.mp hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem layer_kernel_pow (I : Ideal R) (hjm : j ≤ m) :
    RingHom.ker (red I hjm) = layerIdeal I m ^ j := by
  rw [layerIdeal,← Ideal.map_pow]
  apply SetLike.ext
  intro x
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · intro hx
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨x,Ideal.Quotient.eq_zero_iff_mem.mp hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem layer_span (S : Set R) (m : ℕ) :
    layerIdeal (Ideal.span S) m = Ideal.span (proj (Ideal.span S) m '' S) :=
  Ideal.map_span _ _

variable [Fintype ι] [DecidableEq ι] {I : Ideal R}

theorem layer_deep (hjm : j ≤ m) {X : Matrix ι ι (trunc I m)} :
    Deep (layerIdeal I m) j X ↔ (red I hjm).mapMatrix X = 0 := by
  constructor
  · intro h
    apply Matrix.ext
    intro i l
    have h' := h i l
    rw [← layer_kernel_pow I hjm] at h'
    exact h'
  · intro h i l
    rw [← layer_kernel_pow I hjm]
    exact congrArg (fun Y : Matrix ι ι (trunc I j) => Y i l) h

theorem layer_gamma (I : Ideal R) (hm : 1 ≤ m) :
    gamma (ι:=ι) (layerIdeal I m) 1 =
      (GeneralLinearGroup.map (n:=ι) (res I hm)).ker ⊓ GeneralLinearGroup.det.ker := by
  rw [gamma,principal_eq_ker (layer_kernel I hm)]

theorem layer_congr (hjm : j ≤ m) (hjh : j ≤ h)
    {A : GL ι (trunc I m)} {B : GL ι (trunc I h)} {X : Matrix ι ι R}
    (he : GeneralLinearGroup.map (red I hjm) A = GeneralLinearGroup.map (red I hjh) B)
    (hb : Deep (layerIdeal I h) j (B.val-1-(proj I h).mapMatrix X)) :
    Deep (layerIdeal I m) j (A.val-1-(proj I m).mapMatrix X) := by
  rw [layer_deep hjh,map_sub,map_sub,map_one] at hb
  rw [layer_deep hjm,map_sub,map_sub,map_one]
  have he' : (red I hjm).mapMatrix A.val = (red I hjh).mapMatrix B.val := congrArg Units.val he
  rw [he']
  exact hb

/-- The depth-h element is a conjugate by a matrix congruent to one.
The common reduction determines the entire first term of the depth-m element. -/
theorem layer_mark (hm : 2 ≤ m) (hh : 2 ≤ h) {A : GL ι (trunc I m)}
    {B C D : GL ι (trunc I h)} {X : Matrix ι ι R}
    (he : GeneralLinearGroup.map (red I hm) A = GeneralLinearGroup.map (red I hh) B)
    (hx : Deep I 1 X) (hc : GeneralLinearGroup.map (res I (by omega)) C = 1)
    (hd : D.val = 1+(proj I h).mapMatrix X) (hb : B = C*D*C⁻¹) :
    Deep (layerIdeal I m) 2 (A.val-1-(proj I m).mapMatrix X) := by
  apply layer_congr hm hh he
  have hdc : D ∈ principal (layerIdeal I h) 1 := by
    apply mem_principal.mpr
    rw [hd,add_sub_cancel_left]
    intro i l
    rw [pow_one]
    have ht := hx i l
    rw [pow_one] at ht
    exact Ideal.mem_map_of_mem _ ht
  have hcc : C ∈ principal (layerIdeal I h) 1 := by
    rw [principal_eq_ker (layer_kernel I (m:=h) (by omega))]
    exact hc
  rw [hb, sub_sub,← hd]
  exact conjugation_first hdc hcc

theorem proj_smul (I : Ideal R) (m : ℕ) (x : R) (X : Matrix ι ι R) :
    (proj I m).mapMatrix (x • X) = proj I m x • (proj I m).mapMatrix X :=
  Matrix.ext fun i j => map_mul (proj I m) x (X i j)

theorem principal_of_mark {A : GL ι (trunc I m)} {X : Matrix ι ι R}
    (hx : Deep I 1 X) (he : Deep (layerIdeal I m) 2 (A.val-1-(proj I m).mapMatrix X))
    (hm : 1 ≤ m) : GeneralLinearGroup.map (res I hm) A = 1 := by
  change A ∈ (GeneralLinearGroup.map (res I hm)).ker
  rw [← principal_eq_ker (layer_kernel I hm)]
  apply mem_principal.mpr
  apply Deep.recover _ he
  intro i j
  rw [pow_one]
  have h := hx i j
  rw [pow_one] at h
  exact Ideal.mem_map_of_mem _ h

end NewProof.Graded
