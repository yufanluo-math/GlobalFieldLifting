module

public import FiniteCosetInduction
public import Mathlib.Algebra.DirectSum.Module

@[expose] public section


noncomputable section
set_option maxHeartbeats 2600000

namespace LiftingCharZero.CHT

open scoped BigOperators DirectSum

variable {k G W V : Type*} [CommRing k] [Group G]
variable [AddCommGroup W] [AddCommGroup V] [Module k W] [Module k V]
variable (H : Subgroup G) [Fintype (G ⧸ H)]
variable (ρ : G →* (V ≃ₗ[k] V)) (σ : H →* (W ≃ₗ[k] W)) (i : W →ₗ[k] V)

/-- The translate of the chosen constituent block in the original
representation by the representative of the literal left coset. -/
def residualOrbitBlock (j : G ⧸ H) : W →ₗ[k] V :=
  (ρ ((actualInductionCosetFrame H).representatives j)).toLinearMap.comp i

/-- Evaluation of induction coordinates in the original representation
by the sum of the actual translates. -/
def residualOrbitEvaluation : ((G ⧸ H) → W) →ₗ[k] V :=
  ∑ j, (residualOrbitBlock H ρ i j).comp (LinearMap.proj j)

@[simp]
theorem residualOrbitEvaluation_apply (x : (G ⧸ H) → W) :
    residualOrbitEvaluation H ρ i x = ∑ j, residualOrbitBlock H ρ i j (x j) := by
  simp only [residualOrbitEvaluation, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- Orbit evaluation intertwines the genuine finite-coset induction and
the original group action, by the original stabilizer block identity. -/
theorem residualOrbitEvaluation_equivariant (hi : ∀ h w, i (σ h w) = ρ h.1 (i w))
    (g : G) (x : (G ⧸ H) → W) :
    residualOrbitEvaluation H ρ i (induceInCosetFrame (actualInductionCosetFrame H) σ g x) =
      ρ g (residualOrbitEvaluation H ρ i x) := by
  let frame := actualInductionCosetFrame H
  let f := induceInCosetFrame frame σ g x
  change residualOrbitEvaluation H ρ i f = _
  rw [residualOrbitEvaluation_apply, residualOrbitEvaluation_apply, map_sum]
  calc
    _ = ∑ j, residualOrbitBlock H ρ i (frame.perm g j) (f (frame.perm g j)) :=
      (Equiv.sum_comp (frame.perm g) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change ρ (frame.representatives (frame.perm g j)) (i (f (frame.perm g j))) =
          ρ g (ρ (frame.representatives j) (i (x j)))
      rw [show f (frame.perm g j) = σ (inductionCosetBlock frame g j) (x j) from
        induceInCosetFrame_apply_at_column frame σ g j x, hi]
      let a := frame.representatives (frame.perm g j)
      let b := frame.representatives j
      change (ρ a * ρ (a⁻¹ * (g * b))) (i (x j)) = (ρ g * ρ b) (i (x j))
      rw [← map_mul, ← map_mul, mul_inv_cancel_left]

/-- If a residual representation is a single direct orbit of translates
of the prescribed stabilizer block, its actual induction coordinates
are a linear equivalence with the original residual module. -/
theorem residualOrbitEvaluation_bijective (hi : Function.Injective i)
    (hDirect : iSupIndep (fun j => LinearMap.range (residualOrbitBlock H ρ i j)))
    (hSpan : (⨆ j, LinearMap.range (residualOrbitBlock H ρ i j)) = ⊤) :
    Function.Bijective (residualOrbitEvaluation H ρ i) := by
  classical
  let M (j : G ⧸ H) := LinearMap.range (residualOrbitBlock H ρ i j)
  let eBlock (j : G ⧸ H) : W ≃ₗ[k] M j := LinearEquiv.ofInjective _ ((ρ _).injective.comp hi)
  let ep : ((G ⧸ H) → W) ≃ₗ[k] (∀ j, M j) := LinearEquiv.piCongrRight eBlock
  let ed := (DirectSum.linearEquivFunOnFintype k (G ⧸ H) (fun j => M j)).symm
  let ei := LinearEquiv.ofBijective (DirectSum.coeLinearMap M)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hDirect hSpan)
  let e := ep.trans (ed.trans ei)
  have es (j : G ⧸ H) (w : W) : e (Pi.single j w) = residualOrbitBlock H ρ i j w := by
    have he : ep (Pi.single j w) = Pi.single j (eBlock j w) := by
      funext l
      by_cases hl : l = j
      · subst l
        simp [ep]
      · rw [Pi.single_eq_of_ne hl]
        change eBlock l ((Pi.single j w : (G ⧸ H) → W) l) = 0
        rw [Pi.single_eq_of_ne hl, map_zero]
    change ei (ed (ep (Pi.single j w))) = _
    rw [he]
    change DirectSum.coeLinearMap M (ed (Pi.single j (eBlock j w))) = _
    rw [DirectSum.linearEquivFunOnFintype_symm_single]
    exact DirectSum.coeLinearMap_of _ _ _
  have heq : (e : ((G ⧸ H) → W) → V) = residualOrbitEvaluation H ρ i := by
    funext x
    calc
      e x = e (∑ j, Pi.single j (x j)) := congrArg e (Finset.univ_sum_single x).symm
      _ = ∑ j, residualOrbitBlock H ρ i j (x j) := by simp only [map_sum, es]
      _ = _ := (residualOrbitEvaluation_apply H ρ i x).symm
  rw [← heq]
  exact e.bijective

#print axioms residualOrbitEvaluation_equivariant
#print axioms residualOrbitEvaluation_bijective

end LiftingCharZero.CHT
