module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic

@[expose] public section


noncomputable section

namespace LiftingCharZero.CHT

variable {k P G W V : Type*} [CommRing k] [Group P] [Group G]
variable [AddCommGroup W] [AddCommGroup V] [Module k W] [Module k V]

/-- The literal space of P-equivariant maps used for the constituent
multiplicity module. -/
def constituentMultiplicity (τ : P →* (W ≃ₗ[k] W)) (ρ : P →* (V ≃ₗ[k] V)) :
    Submodule k (W →ₗ[k] V) where
  carrier := {f | ∀ g w, f (τ g w) = ρ g (f w)}
  zero_mem' := by intro a w; simp
  add_mem' := by
    intro f f' hf hf' a w
    change f (τ a w) + f' (τ a w) = ρ a (f w + f' w)
    rw [hf a w, hf' a w, map_add]
  smul_mem' := by
    intro c f hf a w
    change c • f (τ a w) = ρ a (c • f w)
    rw [hf a w, map_smul]

variable (τ : P →* (W ≃ₗ[k] W)) (ρ : P →* (V ≃ₗ[k] V))
variable (A : G →* (W ≃ₗ[k] W)) (B : G →* (V ≃ₗ[k] V))
variable (act : G →* MulAut P)
variable (hA : ∀ g a, A g * τ a * (A g)⁻¹ = τ (act g a))
variable (hB : ∀ g a, B g * ρ a * (B g)⁻¹ = ρ (act g a))

private theorem intertwine_apply {M : Type*} [AddCommGroup M] [Module k M]
    (U X Y : M ≃ₗ[k] M) (h : U*X*U⁻¹ = Y) (w : M) :
    U (X w) = Y (U w) := by
  have eq := DFunLike.congr_fun (mul_inv_eq_iff_eq_mul.mp h) w
  exact eq

/-- The action on the literal multiplicity module, with the original
conjugation formula on actual linear maps. -/
def constituentMultiplicityEnd (g : G) :
    constituentMultiplicity τ ρ →ₗ[k] constituentMultiplicity τ ρ where
  toFun f :=
    ⟨(B g).toLinearMap.comp (f.val.comp ((A g)⁻¹).toLinearMap), by
      intro a w
      let a' := (act g)⁻¹ a
      have ha : (act g) a' = a := (act g).apply_symm_apply a
      have hi : (A g)⁻¹ (τ a w) = τ a' ((A g)⁻¹ w) := by
        apply (A g).injective
        change (A g) ((A g).symm (τ a w)) = A g (τ a' ((A g).symm w))
        rw [(A g).apply_symm_apply, intertwine_apply _ _ _ (hA g a'), ha, (A g).apply_symm_apply]
      change B g (f.val ((A g)⁻¹ (τ a w))) = ρ a (B g (f.val ((A g)⁻¹ w)))
      rw [hi, f.property a' ((A g)⁻¹ w), intertwine_apply _ _ _ (hB g a'), ha]⟩
  map_add' f f' := by
    apply Subtype.ext
    ext w
    change B g (f.val (((A g)⁻¹) w) + f'.val (((A g)⁻¹) w)) = _
    exact map_add (B g) _ _
  map_smul' c f := by
    apply Subtype.ext
    ext w
    change B g (c • f.val (((A g)⁻¹) w)) = _
    exact map_smul (B g) c _

/-- The multiplicity action is multiplicative on the original
stabilizer, before quotienting by inertia. -/
def constituentMultiplicityAction : G →* Module.End k (constituentMultiplicity τ ρ) where
  toFun := constituentMultiplicityEnd τ ρ A B act hA hB
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    ext w
    change B 1 (f.val ((A 1)⁻¹ w)) = f.val w
    rw [map_one, map_one, inv_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    ext w
    change B (g*h) (f.val ((A (g*h))⁻¹ w)) =
      B g (B h (f.val ((A h)⁻¹ ((A g)⁻¹ w))))
    rw [map_mul, map_mul, _root_.mul_inv_rev]
    rfl

/-- Evaluation commutes with the actual pair of g-actions. -/
theorem constituentMultiplicity_evaluation
    (g : G) (f : constituentMultiplicity τ ρ) (w : W) :
    (constituentMultiplicityEnd τ ρ A B act hA hB g f).val (A g w) = B g (f.val w) := by
  change B g (f.val ((A g).symm (A g w))) = _
  rw [(A g).symm_apply_apply]

open scoped TensorProduct

/-- The actual tensor evaluation map used for the constituent
isotypic space. -/
def constituentTensorEvaluation :
    W ⊗[k] constituentMultiplicity τ ρ →ₗ[k] V :=
  TensorProduct.lift ((constituentMultiplicity τ ρ).subtype.flip)

theorem constituentTensorEvaluation_apply (w : W) (f : constituentMultiplicity τ ρ) :
    constituentTensorEvaluation τ ρ (w ⊗ₜ[k] f) = f.val w :=
  TensorProduct.lift.tmul _ _

/-- The tensor evaluation map is equivariant for the original
stabilizer. -/
theorem constituentTensorEvaluation_equivariant (g : G) :
    (constituentTensorEvaluation τ ρ).comp
      (TensorProduct.map (A g).toLinearMap (constituentMultiplicityEnd τ ρ A B act hA hB g)) =
      (B g).toLinearMap.comp (constituentTensorEvaluation τ ρ) := by
  apply TensorProduct.ext'
  intro w f
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    constituentTensorEvaluation_apply, constituentMultiplicity_evaluation]

variable (includeP : P →* G)
variable (restrictA : A.comp includeP = τ) (restrictB : B.comp includeP = ρ)

include restrictA restrictB in
/-- The actual finite inertia constituent acts trivially on its
multiplicity space via the original subgroup inclusion. -/
theorem inertia_acts_trivially_on_constituentMultiplicity
    (a : P) (f : constituentMultiplicity τ ρ) :
    constituentMultiplicityEnd τ ρ A B act hA hB (includeP a) f = f := by
  have ha := DFunLike.congr_fun restrictA a
  have hb := DFunLike.congr_fun restrictB a
  change A (includeP a) = τ a at ha
  change B (includeP a) = ρ a at hb
  apply Subtype.ext
  ext w
  change B (includeP a) (f.val ((A (includeP a))⁻¹ w)) = f.val w
  rw [ha, hb, ← f.property a ((τ a)⁻¹ w)]
  change f.val (τ a ((τ a).symm w)) = _
  rw [(τ a).apply_symm_apply]

include restrictA restrictB in
/-- The multiplicity representation acts through the actual quotient
by the image of the prescribed normal inertia subgroup. -/
theorem constituentMultiplicity_descends
    (N : Subgroup G) [N.Normal] (hN : includeP.range = N) :
    ∃ q : G ⧸ N →* Module.End k (constituentMultiplicity τ ρ),
      q.comp (QuotientGroup.mk' N) = constituentMultiplicityAction τ ρ A B act hA hB := by
  let ρM := constituentMultiplicityAction τ ρ A B act hA hB
  have ker (g : G) (hg : g ∈ N) : ρM g = 1 := by
    rw [← hN] at hg
    obtain ⟨a, rfl⟩ := hg
    apply LinearMap.ext
    intro f
    exact inertia_acts_trivially_on_constituentMultiplicity τ ρ A B act hA hB includeP restrictA restrictB a f
  exact ⟨QuotientGroup.lift N ρM ker, rfl⟩

#print axioms constituentMultiplicity_evaluation
#print axioms constituentTensorEvaluation_equivariant
#print axioms inertia_acts_trivially_on_constituentMultiplicity
#print axioms constituentMultiplicity_descends

end LiftingCharZero.CHT
