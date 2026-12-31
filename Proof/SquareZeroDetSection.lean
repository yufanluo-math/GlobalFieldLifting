module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section


/-! Normalized fixed-determinant set-theoretic sections for the actual
square-zero reduction of matrices. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (f : R →+* S) (surj : Function.Surjective f)
  (square : ∀ x : R, f x = 0 → x ^ 2 = 0)

include surj square in
private theorem isUnit_of_squareZero_map (x : R) (hx : IsUnit (f x)) : IsUnit x := by
  obtain ⟨y₀, hy₀⟩ := hx.exists_right_inv
  obtain ⟨y, hy⟩ := surj y₀
  have hxy : f (x * y - 1) = 0 := by rw [map_sub, map_mul, hy, hy₀, map_one, sub_self]
  have hnil : IsNilpotent (x * y - 1) := ⟨2, square _ hxy⟩
  have h : 1 + (x * y - 1) = x * y := by rw [add_comm, sub_add_cancel]
  exact isUnit_of_mul_isUnit_left (h ▸ hnil.isUnit_one_add)

include surj in
theorem exists_linear_lift_with_det_of_reflectsUnits
    (reflectsUnits : ∀ x : R, IsUnit (f x) → IsUnit x) (i₀ : ι) (A : GL ι S) (δ : Rˣ)
    (hδ : Units.map f δ = GeneralLinearGroup.det A) :
    ∃ B : GL ι R, GeneralLinearGroup.map f B = A ∧ GeneralLinearGroup.det B = δ := by
  choose entries hentries using fun i j => surj (A.val i j)
  let B : Matrix ι ι R := Matrix.of entries
  have hB (i j : ι) : f (B i j) = A.val i j := hentries i j
  have hB' : f.mapMatrix B = A.val := Matrix.ext hB
  have hdet : IsUnit (Matrix.det B) := reflectsUnits _ (by
    rw [f.map_det, hB']
    exact (GeneralLinearGroup.det A).isUnit)
  let B₀ := GeneralLinearGroup.mk'' B hdet
  have hB₀ : GeneralLinearGroup.map f B₀ = A := Units.ext hB'
  let u := δ * (GeneralLinearGroup.det B₀)⁻¹
  have hu : Units.map f.toMonoidHom u = 1 := by
    have hm := (GeneralLinearGroup.map_det f B₀).symm.trans (congrArg GeneralLinearGroup.det hB₀)
    change Units.map f.toMonoidHom (δ * (GeneralLinearGroup.det B₀)⁻¹) = 1
    rw [map_mul, map_inv]
    exact (congrArg₂ (· * ·) hδ (congrArg Inv.inv hm)).trans (mul_inv_cancel _)
  have huf : f (u : R) = 1 := congrArg Units.val hu
  let C := Matrix.updateRow B i₀ ((u : R) • B i₀)
  have hC : C.det = δ.val := by
    change (Matrix.updateRow B i₀ ((u : R) • B i₀)).det = δ.val
    rw [det_updateRow_smul, updateRow_eq_self]
    exact congrArg Units.val (show u * GeneralLinearGroup.det B₀ = δ by simp [u, mul_assoc])
  let C' := GeneralLinearGroup.mk'' C (hC.symm ▸ δ.isUnit)
  refine ⟨C', GeneralLinearGroup.ext ?_, Units.ext hC⟩
  intro i j
  change f (C i j) = A.val i j
  by_cases hi : i = i₀
  · subst i
    change f (Matrix.updateRow B i₀ ((u : R) • B i₀) i₀ j) = _
    rw [updateRow_self, Pi.smul_apply, smul_eq_mul, map_mul, huf, one_mul, hB]
  · change f (Matrix.updateRow B i₀ ((u : R) • B i₀) i j) = _
    rw [updateRow_ne hi, hB]

include surj square in
theorem exists_linear_lift_with_det (i₀ : ι) (A : GL ι S) (δ : Rˣ)
    (hδ : Units.map f δ = GeneralLinearGroup.det A) :
    ∃ B : GL ι R, GeneralLinearGroup.map f B = A ∧ GeneralLinearGroup.det B = δ :=
  exists_linear_lift_with_det_of_reflectsUnits f surj
    (isUnit_of_squareZero_map f surj square) i₀ A δ hδ

variable {G : Type*} [Group G] [TopologicalSpace G]

include surj square in
/-- A normalized locally constant section with the chosen determinant.
The normalization is imposed on the common pair of reduced matrix and
determinant, so it preserves local constancy at the identity. -/
theorem exists_normalized_det_section (i₀ : ι) (P : G →* GL ι S) (δ : G →* Rˣ)
    (compat : ∀ g, Units.map f (δ g) = GeneralLinearGroup.det (P g))
    (hP : IsLocallyConstant (P : G → GL ι S)) (hδ : IsLocallyConstant (δ : G → Rˣ)) :
    ∃ s : G → GL ι R, IsLocallyConstant s ∧ s 1 = 1 ∧
      (∀ g, GeneralLinearGroup.map f (s g) = P g) ∧ (∀ g, GeneralLinearGroup.det (s g) = δ g) := by
  classical
  let Pair := {q : GL ι S × Rˣ // Units.map f q.2 = GeneralLinearGroup.det q.1}
  let pair : G → Pair := fun g => ⟨(P g, δ g), compat g⟩
  choose L hL using fun q : Pair => exists_linear_lift_with_det f surj square i₀ q.val.1 q.val.2 q.prop
  let lift (q : Pair) : GL ι R := if q.val = (1, 1) then 1 else L q
  refine ⟨lift ∘ pair, ?_, ?_, ?_, ?_⟩
  · apply IsLocallyConstant.comp _ lift
    apply (IsLocallyConstant.iff_eventually_eq pair).mpr
    intro g
    filter_upwards [hP.eventually_eq g, hδ.eventually_eq g] with x hx hy
    exact Subtype.ext (Prod.ext hx hy)
  · have h : (pair (1 : G)).val = (1, 1) := Prod.ext (map_one P) (map_one δ)
    exact if_pos h
  · intro g
    change GeneralLinearGroup.map f (lift (pair g)) = P g
    by_cases h : (pair g).val = (1, 1)
    · rw [show lift (pair g) = 1 from if_pos h, map_one]
      exact (congrArg Prod.fst h).symm
    · rw [show lift (pair g) = L (pair g) from if_neg h]
      exact (hL (pair g)).1
  · intro g
    change GeneralLinearGroup.det (lift (pair g)) = δ g
    by_cases h : (pair g).val = (1, 1)
    · rw [show lift (pair g) = 1 from if_pos h, map_one]
      exact (congrArg Prod.snd h).symm
    · rw [show lift (pair g) = L (pair g) from if_neg h]
      exact (hL (pair g)).2

section Adic

variable (I : Ideal R) {m t : ℕ}

theorem factorPow_surjective (I : Ideal R) (m t : ℕ) :
    Function.Surjective (Ideal.Quotient.factorPow I (show m ≤ m + t by omega)) :=
  Ideal.Quotient.factor_surjective _

theorem factorPow_kernel_square (ht : t ≤ m)
    (x : R ⧸ I ^ (m + t))
    (hx : Ideal.Quotient.factorPow I (show m ≤ m + t by omega) x = 0) : x ^ 2 = 0 := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (I ^ m) x = 0 at hx
  have hx' := (Ideal.Quotient.eq_zero_iff_mem).mp hx
  have hm : x ^ 2 ∈ I ^ m * I ^ m := by rw [pow_two]; exact Ideal.mul_mem_mul hx' hx'
  rw [← pow_add] at hm
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_pow_right (by omega) hm)

end Adic

#print axioms exists_linear_lift_with_det
#print axioms exists_normalized_det_section
#print axioms factorPow_kernel_square

end LiftingAudit
