module

public import GlobalProof.CompactGalois
public import Mathlib.FieldTheory.PurelyInseparable.Basic

@[expose] public section


/-!
# Finite quotients over an imperfect field

Take the normal closure of a finite field cutting out the open kernel,
then intersect it with the separable closure. Fixing this intersection
fixes every element of the original field, since a suitable iterated
Frobenius of that element is separable.
-/
noncomputable section
namespace GlobalProof.FF.Chebo
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

theorem cut_out {A : Type} [Group A] {f : Gal(AlgebraicClosure K/K) →* A}
    (hf : IsLocallyConstant f) :
    ∃ (E : IntermediateField K Ω) (_ : FiniteDimensional K E) (_ : IsGalois K E),
      ∀ g h : Γ, g.restrictNormal E = h.restrictNormal E → f g = f h := by
  let U : Set Γ := {g | f g = 1}
  have hu : U ∈ nhds (1 : Γ) := (hf.isOpen_fiber 1).mem_nhds (map_one f)
  rw [krullTopology_mem_nhds_one_iff] at hu
  obtain ⟨D,fd,hD⟩ := hu
  let N := IntermediateField.normalClosure K D Ω
  let T := separableClosure K Ω
  let E := N ⊓ T
  let : IsGalois K E := IsGalois.mk
  refine ⟨E,inferInstance,inferInstance,fun g h he => ?_⟩
  suffices eq : f (h⁻¹ * g) = 1 by
    rw [map_mul,map_inv,inv_mul_eq_one] at eq
    exact eq.symm
  apply hD
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let q := ringExpChar T
  let : ExpChar Ω q := expChar_of_injective_ringHom (algebraMap T Ω).injective q
  obtain ⟨m,z,hz⟩ := IsPurelyInseparable.pow_mem T q x
  have hs : x ^ q ^ m ∈ T := by rw [← hz]; exact z.property
  let y : E := ⟨x ^ q ^ m, pow_mem (show x ∈ N from IntermediateField.le_normalClosure D hx) _,hs⟩
  have hp : g (x ^ q ^ m) = h (x ^ q ^ m) := by
    change g (algebraMap E Ω y) = h (algebraMap E Ω y)
    rw [← AlgEquiv.restrictNormal_commutes g E,← AlgEquiv.restrictNormal_commutes h E,he]
  rw [map_pow,map_pow] at hp
  change h.symm (g x) = x
  exact h.symm_apply_eq.mpr ((iterateFrobenius Ω q m).injective hp)

#print axioms cut_out
end GlobalProof.FF.Chebo
end
