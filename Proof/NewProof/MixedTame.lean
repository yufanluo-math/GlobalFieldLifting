module

public import NewProof.MixedIntegral
public import NewProof.SelmerAdic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! From the finite tame presentation to an integral representation with
the required determinant. No compatibility of the finite choices is assumed.
Uniqueness on tame generators proves it before taking the adic limit. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix Selmer
variable {R ι H : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Group H]
variable {I : Ideal R} {a n p q : ℕ}

theorem power_leading {A : GL ι R} (ha : 1 ≤ a) (hA : A ∈ principal I a) (k : ℕ) :
    Deep I (a+1) ((A^k).val-1-k • (A.val-1)) := by
  induction k with
  | zero =>
    rw [pow_zero,Units.val_one,sub_self,zero_smul,sub_zero]
    exact Deep.zero
  | succ k ih =>
    have h := (mem_principal.mp ((principal I a).pow_mem hA k)).mul (mem_principal.mp hA)
    rw [pow_succ,Units.val_mul,add_smul,one_smul,
      show (A^k).val*A.val-1-(k • (A.val-1)+(A.val-1)) =
        ((A^k).val-1-k • (A.val-1))+((A^k).val-1)*(A.val-1) by noncomm_ring]
    exact ih.add (h.weaken (by omega))

theorem power_next {A : GL ι R} (ha : 1 ≤ a) (hA : A ∈ principal I a)
    (hp : (p:R) ∈ I) : A^p ∈ principal I (a+1) := by
  have h : Deep I (a+1) (p • (A.val-1)) := by
    intro i j
    rw [Matrix.smul_apply,nsmul_eq_mul,pow_succ,mul_comm (p:R)]
    exact Ideal.mul_mem_mul (mem_principal.mp hA i j) hp
  apply mem_principal.mpr
  simpa only [sub_add_cancel] using (power_leading ha hA p).add h

theorem principal_exponent {A : GL ι R} (hA : A ∈ principal I 1)
    (hp : (p:R) ∈ I) (hn : IsNilpotent I) : ∃ r : ℕ, A^(p^r) = 1 := by
  have h (r : ℕ) : A^(p^r) ∈ principal I (r+1) := by
    induction r with
    | zero => simpa using hA
    | succ r ih => rw [pow_succ,pow_mul]; exact power_next (by omega) ih hp
  obtain ⟨r,hr⟩ := hn
  refine ⟨r,Units.ext (sub_eq_zero.mp (Matrix.ext fun i j => ?_))⟩
  have hz := (mem_principal.mp (h r)).weaken (Nat.le_succ r) i j
  rw [hr] at hz
  exact hz

variable [TopologicalSpace H] {φ τ : H}

/-- The classical local tame presentation, in finite quotients.
The subgroup W denotes wild inertia. Its finite images have exponent
dividing a power of the residue cardinality. -/
structure Tame (H : Type) [Group H] [TopologicalSpace H] (φ τ : H) (q : ℕ) where
  W : Subgroup H
  wild : ∀ {E : Type} [Group E] [Finite E] (A : H →* E), IsLocallyConstant A →
    ∀ g ∈ W, ∃ r : ℕ, A g ^ (q^r) = 1
  realize : ∀ {E : Type} [Group E] [Finite E] (F T : E), F*T*F⁻¹ = T^q →
    ∃ A : H →* E, IsLocallyConstant A ∧ W ≤ A.ker ∧ A φ = F ∧ A τ = T
  unique : ∀ {E : Type} [Group E] [Finite E] (A B : H →* E),
    IsLocallyConstant A → IsLocallyConstant B → W ≤ A.ker → W ≤ B.ker →
    A φ = B φ → A τ = B τ → A = B

theorem Tame.kill (D : Tame H φ τ q) (hpq : p.Coprime q) (hp : (p:R) ∈ I)
    (hn : IsNilpotent I) [Finite R] {A : H →* GL ι R} (hc : IsLocallyConstant A)
    (hA : ∀ g, A g ∈ principal I 1) : D.W ≤ A.ker := by
  intro g hg
  obtain ⟨r,hr⟩ := principal_exponent (hA g) hp hn
  obtain ⟨s,hs⟩ := D.wild A hc g hg
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hr) (orderOf_dvd_of_pow_eq_one hs)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (by rwa [(hpq.pow r s).gcd_eq_one] at hd))

variable [IsAdicComplete I R] [∀ m : ℕ, Finite (trunc I m)]

theorem unit_ext (I : Ideal R) [IsAdicComplete I R] {A B : GL ι R}
    (he : ∀ m, GeneralLinearGroup.map (proj I m) A = GeneralLinearGroup.map (proj I m) B) :
    A = B := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply (IsHausdorff.eq_iff_smodEq (I:=I)).mpr
  intro m
  have h : proj I m (A.val i j) = proj I m (B.val i j) :=
    congrArg (fun C : GL ι (trunc I m) => C.val i j) (he m)
  exact SModEq.sub_mem.mpr
    (by simpa only [smul_eq_mul,Ideal.mul_top] using Ideal.Quotient.eq.mp h)

/-- Realization from the finite quotient presentation, with an arbitrary
finite representation A prescribed at height n. The principal congruence
condition suffices to guarantee triviality on wild inertia. -/
theorem Tame.integral (D : Tame H φ τ q) (hpq : p.Coprime q) (hp : (p:R) ∈ I)
    {A : H →* GL ι (trunc I n)} (hc : IsLocallyConstant A)
    (hA : ∀ g, A g ∈ principal (layerIdeal I n) 1)
    {F T : GL ι R} (hf : GeneralLinearGroup.det F = 1) (ht : GeneralLinearGroup.det T = 1)
    (hr : F*T*F⁻¹ = T^q) (hφ : A φ = GeneralLinearGroup.map (proj I n) F)
    (hτ : A τ = GeneralLinearGroup.map (proj I n) T) :
    ∃ σ : H →* GL ι R, D.W ≤ σ.ker ∧ σ φ = F ∧ σ τ = T ∧
      (∀ g, GeneralLinearGroup.map (proj I n) (σ g) = A g ∧ GeneralLinearGroup.det (σ g) = 1) ∧
      ∀ m : ℕ, IsLocallyConstant (fun g => GeneralLinearGroup.map (proj I m) (σ g)) := by
  let redM := fun m => GeneralLinearGroup.map (n:=ι) (proj I m)
  have hrel (m) : redM m F * redM m T * (redM m F)⁻¹ = redM m T ^ q := by
    rw [← map_inv,← map_mul,← map_mul,hr,map_pow]
  choose ρ hρ using fun m => D.realize _ _ (hrel m)
  have hcomp {m k} (h : m ≤ k) (g) :
      GeneralLinearGroup.map (Ideal.Quotient.factorPow I h) (ρ k g) = ρ m g := by
    let f := GeneralLinearGroup.map (n:=ι) (Ideal.Quotient.factorPow I h)
    have he : f.comp (ρ k) = ρ m := by
      apply D.unique _ _ ((hρ k).1.comp f) (hρ m).1 _ (hρ m).2.1
      · rw [MonoidHom.comp_apply,(hρ k).2.2.1,(hρ m).2.2.1]; rfl
      · rw [MonoidHom.comp_apply,(hρ k).2.2.2,(hρ m).2.2.2]; rfl
      · intro x hx
        rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp ((hρ k).2.1 hx),map_one]
    exact DFunLike.congr_fun he g
  let σ := adicRepresentation I ρ hcomp
  have hs (m g) : redM m (σ g) = ρ m g := adicRepresentation_reduce I ρ hcomp g m
  have hpn : (p:trunc I n) ∈ layerIdeal I n := by
    rw [← map_natCast (proj I n)]; exact Ideal.mem_map_of_mem _ hp
  have ha : ρ n = A :=
    D.unique _ _ (hρ n).1 hc (hρ n).2.1 (D.kill hpq hpn (layer_nilpotent I n) hc hA)
      ((hρ n).2.2.1.trans hφ.symm) ((hρ n).2.2.2.trans hτ.symm)
  refine ⟨σ,?_,unit_ext I (fun m => (hs m φ).trans (hρ m).2.2.1),
    unit_ext I (fun m => (hs m τ).trans (hρ m).2.2.2),?_,?_⟩
  · intro g hg
    apply unit_ext I
    intro m
    exact (hs m g).trans ((MonoidHom.mem_ker.mp ((hρ m).2.1 hg)).trans (map_one _).symm)
  · intro g
    refine ⟨(hs n g).trans (DFunLike.congr_fun ha g),?_⟩
    apply adicRepresentation_det I ρ hcomp (1 : H →* Rˣ)
    intro m
    have hd : GeneralLinearGroup.det.comp (ρ m) = (1 : H →* (trunc I m)ˣ) := by
      apply D.unique _ _ ((hρ m).1.comp GeneralLinearGroup.det) (IsLocallyConstant.const 1)
      · intro x hx
        rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp ((hρ m).2.1 hx),map_one]
      · exact fun _ _ => rfl
      · rw [MonoidHom.comp_apply,(hρ m).2.2.1,GeneralLinearGroup.map_det,hf,map_one]; rfl
      · rw [MonoidHom.comp_apply,(hρ m).2.2.2,GeneralLinearGroup.map_det,ht,map_one]; rfl
    exact (DFunLike.congr_fun hd g).trans (map_one _).symm
  · intro m
    have he : (fun g => GeneralLinearGroup.map (proj I m) (σ g)) = ρ m := funext (hs m)
    rw [he]
    exact (hρ m).1

end NewProof.Mixed
