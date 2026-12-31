module

public import DependentBlockDiagonalGL
public import OriginalOrbitComponentTensorLift
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Pi

@[expose] public section


noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 450000

namespace LiftingCharZero.CHT

open Matrix
open scoped BigOperators MatrixGroups DirectSum

variable {R k G V J : Type*} [CommRing R] [Field k] [Group G]
variable [TopologicalSpace R] [TopologicalSpace G] [IsTopologicalGroup G]
variable [AddCommGroup V] [Module k V] [Fintype J] [DecidableEq J]
variable (D : J → Type*) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

private def dependentVectorCurry :
    ((Σ j, D j) → k) ≃ₗ[k] (∀ j, D j → k) where
  toFun x j i := x ⟨j, i⟩
  invFun y ji := y ji.fst ji.snd
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Assemble continuous integral lifts of all original invariant blocks.
The residual equivalence is in the original vector space and the
determinant uses its original action and the product of the block
corrections. -/
theorem assemble_original_orbit_lifts
    (ρ : G →* (V ≃ₗ[k] V)) (U : J → Submodule k V) (hD : iSupIndep U)
    (hT : (⨆ j, U j) = ⊤) (red : R →+* k) (θ : kˣ →* Rˣ)
    (Lift : ∀ j, G →* GL (D j) R) (cLift : ∀ j, Continuous (Lift j))
    (e : ∀ j, (D j → k) ≃ₗ[k] U j)
    (hE : ∀ j g x, (e j ((GeneralLinearGroup.map red (Lift j g)).val *ᵥ x)).val =
      ρ g (e j x).val)
    (ε : J → G → Rˣ) (hdet : ∀ j g, GeneralLinearGroup.det (Lift j g) =
      ε j g * θ (GeneralLinearGroup.det (GeneralLinearGroup.map red (Lift j g)))) :
    ∃ (L : G →* GL (Σ j, D j) R) (E : ((Σ j, D j) → k) ≃ₗ[k] V),
      Continuous L ∧
      (∀ g x, E ((GeneralLinearGroup.map red (L g)).val *ᵥ x) = ρ g (E x)) ∧
      ∀ g, GeneralLinearGroup.det (L g) = (∏ j, ε j g) * θ (LinearEquiv.det (ρ g)) := by
  let L := dependentBlockDiagonalLift D Lift
  let a := LinearEquiv.ofBijective (DirectSum.coeLinearMap U)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hD hT)
  let b := DirectSum.linearEquivFunOnFintype k J (fun j => ↥(U j))
  let E := (dependentVectorCurry D).trans ((LinearEquiv.piCongrRight e).trans (b.symm.trans a))
  have hsum (x : (Σ j, D j) → k) : E x = ∑ j, (e j (fun i => x ⟨j, i⟩)).val := by
    let y := fun j => e j (fun i => x ⟨j, i⟩)
    change a (b.symm y) = ∑ j, (y j).val
    have hy (j : J) : (b.symm y) j = y j := by
      exact congrFun (b.apply_symm_apply y) j
    calc
      a (b.symm y) = a (∑ j, DirectSum.of (fun j => ↥(U j)) j (b.symm y j)) := by
        rw [DirectSum.sum_univ_of]
      _ = ∑ j, (y j).val := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hy]
        change DirectSum.coeLinearMap U (DirectSum.of (fun j => ↥(U j)) j (y j)) = (y j).val
        rw [DirectSum.coeLinearMap_of]
  have hEquiv (g : G) (x : (Σ j, D j) → k) :
      E ((GeneralLinearGroup.map red (L g)).val *ᵥ x) = ρ g (E x) := by
    rw [hsum, hsum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hE j]
    congr 2
    funext i
    change ((GeneralLinearGroup.map red (dependentBlockDiagonalGL D (fun l => Lift l g))).val *ᵥ x)
        ⟨j, i⟩ = ((GeneralLinearGroup.map red (Lift j g)).val *ᵥ fun i => x ⟨j, i⟩) i
    rw [dependentBlockDiagonalGL_red, dependentBlockDiagonalGL_mulVec]
  have hdet₀ (g : G) :
      GeneralLinearGroup.det (GeneralLinearGroup.map red (L g)) = LinearEquiv.det (ρ g) := by
    rw [← det_matrixGroupLinearHom_tensor, ← LinearEquiv.det_conj _ E]
    congr 1
    apply LinearEquiv.ext
    intro x
    change E ((GeneralLinearGroup.map red (L g)).val *ᵥ E.symm x) = ρ g x
    rw [hEquiv, E.apply_symm_apply]
  refine ⟨L, E, dependentBlockDiagonalGL_continuous D Lift cLift, hEquiv, fun g => ?_⟩
  rw [← hdet₀, show L g = dependentBlockDiagonalGL D (fun j => Lift j g) from rfl,
    dependentBlockDiagonalGL_det, dependentBlockDiagonalGL_red,
    dependentBlockDiagonalGL_det, map_prod]
  simp only [hdet, Finset.prod_mul_distrib]

#print axioms assemble_original_orbit_lifts

end LiftingCharZero.CHT
