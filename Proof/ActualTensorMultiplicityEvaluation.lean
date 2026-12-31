module

public import ConstituentMultiplicityAction
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section


noncomputable section
set_option maxHeartbeats 13500000
set_option synthInstance.maxHeartbeats 800000

namespace LiftingCharZero.CHT

open scoped TensorProduct

variable {k P W V J : Type*} [Field k] [Group P]
variable [AddCommGroup W] [Module k W] [Nontrivial W] [Module.Finite k W]
variable [AddCommGroup V] [Module k V] [Fintype J] [DecidableEq J]

/-- The original evaluation map is a linear isomorphism for an
isotypic block with its original inertia action. The hypothesis on
equivariant endomorphisms is the precise scalar conclusion of Schur's
lemma. -/
theorem actual_tensor_multiplicity_evaluation_equiv
    (τ : P →* (W ≃ₗ[k] W)) (ρ : P →* (V ≃ₗ[k] V))
    (e : V ≃ₗ[k] (J → W)) (he : ∀ p x j, e (ρ p x) j = τ p (e x j))
    (schur : ∀ F : Module.End k W, (∀ p x, F (τ p x) = τ p (F x)) →
      ∃ c : k, F = c • LinearMap.id) :
    ∃ E : W ⊗[k] constituentMultiplicity τ ρ ≃ₗ[k] V,
      E.toLinearMap = constituentTensorEvaluation τ ρ := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let β := Module.finBasis k W
  have hcoord : ∃ j, β.repr w₀ j ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hw₀
    apply β.repr.injective
    ext j
    rw [hn, map_zero, Finsupp.zero_apply]
  obtain ⟨i,hi⟩ := hcoord
  let ℓ : W →ₗ[k] k := ((β.repr w₀ i)⁻¹) • (Finsupp.lapply i).comp β.repr.toLinearMap
  have hℓ : ℓ w₀ = 1 := by
    change (β.repr w₀ i)⁻¹ * β.repr w₀ i = 1
    exact inv_mul_cancel₀ hi
  let M := constituentMultiplicity τ ρ
  let d : M →ₗ[k] (J → k) :=
    { toFun := fun f j => ℓ (e (f.val w₀) j)
      map_add' := fun f f' => funext fun j => by
        change ℓ (e (f.val w₀ + f'.val w₀) j) = _
        simp only [map_add, Pi.add_apply]
      map_smul' := fun c f => funext fun j => by
        change ℓ (e (c • f.val w₀) j) = _
        simp only [map_smul, Pi.smul_apply, RingHom.id_apply] }
  have hfEval (f : M) (w : W) (j : J) : e (f.val w) j = d f j • w := by
    let F : Module.End k W := (LinearMap.proj j).comp (e.toLinearMap.comp f.val)
    have hF (p : P) (x : W) : F (τ p x) = τ p (F x) := by
      change e (f.val (τ p x)) j = τ p (e (f.val x) j)
      rw [f.property p x, he]
    obtain ⟨c,hc⟩ := schur F hF
    have hFw (x : W) : F x = c • x := by
      rw [hc]
      rfl
    have hd : d f j = c := by
      change ℓ (F w₀) = c
      rw [hFw, map_smul, hℓ, smul_eq_mul, mul_one]
    change F w = d f j • w
    rw [hFw, hd]
  have hdinj : Function.Injective d := by
    intro f g h
    apply Subtype.ext
    ext w
    apply e.injective
    funext j
    rw [hfEval, hfEval, h]
  have hdsurj : Function.Surjective d := by
    intro c
    let d₀ : W →ₗ[k] (J → W) := LinearMap.pi fun j => c j • LinearMap.id
    let g : W →ₗ[k] V := e.symm.toLinearMap.comp d₀
    have hg (w : W) (j : J) : e (g w) j = c j • w := by
      change e (e.symm (d₀ w)) j = _
      rw [e.apply_symm_apply]
      rfl
    have hge (p : P) (w : W) : g (τ p w) = ρ p (g w) := by
      apply e.injective
      funext j
      rw [hg, he, hg, map_smul]
    refine ⟨⟨g,hge⟩, ?_⟩
    funext j
    change ℓ (e (g w₀) j) = c j
    rw [hg, map_smul, hℓ, smul_eq_mul, mul_one]
  let ec := LinearEquiv.ofBijective d ⟨hdinj,hdsurj⟩
  let E := (TensorProduct.congr (LinearEquiv.refl k W) ec).trans
    ((TensorProduct.piScalarRight k k W J).trans e.symm)
  refine ⟨E, ?_⟩
  apply TensorProduct.ext'
  intro w f
  change e.symm (TensorProduct.piScalarRight k k W J
    (TensorProduct.congr (LinearEquiv.refl k W) ec (w ⊗ₜ[k] f))) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul, constituentTensorEvaluation_apply]
  apply e.injective
  rw [e.apply_symm_apply]
  funext j
  exact (hfEval f w j).symm

#print axioms actual_tensor_multiplicity_evaluation_equiv

end LiftingCharZero.CHT
