module

public import ConstituentMultiplicityAction
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

@[expose] public section


noncomputable section

namespace LiftingCharZero.CHT

open scoped TensorProduct

variable {k P G W V : Type*} [CommRing k] [Group P] [Group G]
variable [AddCommGroup W] [AddCommGroup V] [Module k W] [Module k V]
variable (τ : P →* (W ≃ₗ[k] W)) (ρ : P →* (V ≃ₗ[k] V))
variable (A : G →* (W ≃ₗ[k] W)) (B : G →* (V ≃ₗ[k] V))
variable (act : G →* MulAut P)
variable (hA : ∀ g a, A g * τ a * (A g)⁻¹ = τ (act g a))
variable (hB : ∀ g a, B g * ρ a * (B g)⁻¹ = ρ (act g a))

local notation "M" => constituentMultiplicity τ ρ

/-- The actual multiplicity action by conjugation takes values in
linear automorphisms of the original equivariant Hom space. -/
def constituentMultiplicityLinearAction : G →* (M ≃ₗ[k] M) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k M).toMonoidHom.comp
    (constituentMultiplicityAction τ ρ A B act hA hB).toHomUnits

theorem constituentMultiplicityLinearAction_toLinearMap (g : G) :
    (constituentMultiplicityLinearAction τ ρ A B act hA hB g).toLinearMap =
      constituentMultiplicityEnd τ ρ A B act hA hB g := rfl

theorem constituentMultiplicityLinearAction_apply (g : G) (f : M) (w : W) :
    (constituentMultiplicityLinearAction τ ρ A B act hA hB g f).val w =
      B g (f.val ((A g)⁻¹ w)) := rfl

variable (includeP : P →* G)
variable (restrictA : A.comp includeP = τ) (restrictB : B.comp includeP = ρ)
variable (N : Subgroup G) [N.Normal] (hN : includeP.range = N)

/-- Quotient the original linear action by the literal included
normal subgroup on which that action is trivial. -/
def constituentMultiplicityQuotientAction : G ⧸ N →* (M ≃ₗ[k] M) :=
  QuotientGroup.lift N (constituentMultiplicityLinearAction τ ρ A B act hA hB) (by
    intro g hg
    rw [← hN] at hg
    obtain ⟨a, rfl⟩ := hg
    apply LinearEquiv.ext
    intro f
    exact inertia_acts_trivially_on_constituentMultiplicity
      τ ρ A B act hA hB includeP restrictA restrictB a f)

theorem constituentMultiplicityQuotientAction_comp :
    (constituentMultiplicityQuotientAction τ ρ A B act hA hB includeP restrictA restrictB N hN).comp
      (QuotientGroup.mk' N) = constituentMultiplicityLinearAction τ ρ A B act hA hB := rfl

/-- Evaluation intertwines the original stabilizer action with its
actual constituent action and the multiplicity action on its quotient. -/
theorem constituentMultiplicityQuotientEvaluation_equivariant (g : G) :
    let μ := constituentMultiplicityQuotientAction τ ρ A B act hA hB includeP restrictA restrictB N hN
    (constituentTensorEvaluation τ ρ).comp
      (TensorProduct.map (A g).toLinearMap (μ (QuotientGroup.mk' N g)).toLinearMap) =
      (B g).toLinearMap.comp (constituentTensorEvaluation τ ρ) :=
  constituentTensorEvaluation_equivariant τ ρ A B act hA hB g

variable [TopologicalSpace G]
variable [TopologicalSpace (W ≃ₗ[k] W)] [DiscreteTopology (W ≃ₗ[k] W)]
variable [TopologicalSpace (V ≃ₗ[k] V)] [DiscreteTopology (V ≃ₗ[k] V)]
variable [TopologicalSpace ((constituentMultiplicity τ ρ) ≃ₗ[k] (constituentMultiplicity τ ρ))]
variable [DiscreteTopology ((constituentMultiplicity τ ρ) ≃ₗ[k] (constituentMultiplicity τ ρ))]

/-- The original multiplicity action is continuous for the discrete
residual actions on its source, target and Hom space. -/
theorem constituentMultiplicityLinearAction_continuous
    (cA : Continuous A) (cB : Continuous B) :
    Continuous (constituentMultiplicityLinearAction τ ρ A B act hA hB) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have ha := cA.continuousAt (x := g)
  have hb := cB.continuousAt (x := g)
  rw [ContinuousAt, nhds_discrete (W ≃ₗ[k] W), Filter.tendsto_pure] at ha
  rw [ContinuousAt, nhds_discrete (V ≃ₗ[k] V), Filter.tendsto_pure] at hb
  rw [ContinuousAt, nhds_discrete (M ≃ₗ[k] M), Filter.tendsto_pure]
  filter_upwards [ha, hb] with g' hgA hgB
  apply LinearEquiv.ext
  intro f
  apply Subtype.ext
  apply LinearMap.ext
  intro w
  rw [constituentMultiplicityLinearAction_apply, constituentMultiplicityLinearAction_apply, hgA, hgB]

/-- The quotient continuity uses the topology of the same original
stabilizer quotient used by the tame lift. -/
theorem constituentMultiplicityQuotientAction_continuous
    (cA : Continuous A) (cB : Continuous B) :
    Continuous (constituentMultiplicityQuotientAction
      τ ρ A B act hA hB includeP restrictA restrictB N hN) :=
  (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    (constituentMultiplicityLinearAction_continuous τ ρ A B act hA hB cA cB)

#print axioms constituentMultiplicityQuotientAction
#print axioms constituentMultiplicityQuotientEvaluation_equivariant
#print axioms constituentMultiplicityQuotientAction_continuous

end LiftingCharZero.CHT
