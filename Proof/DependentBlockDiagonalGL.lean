module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section


noncomputable section
set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 510000

namespace LiftingCharZero.CHT

open Matrix
open scoped MatrixGroups

variable {R k G J : Type*} [CommRing R] [CommRing k] [Group G] [Fintype J] [DecidableEq J]
variable (D : J → Type*) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

/-- Block-diagonal assembly of invertible matrices of the original
different block sizes. -/
def dependentBlockDiagonalGL : (∀ j, GL (D j) R) →* GL (Σ j, D j) R where
  toFun B :=
    ⟨Matrix.blockDiagonal' (fun j => (B j).val), Matrix.blockDiagonal' (fun j => (B j).inv),
      by
        rw [← Matrix.blockDiagonal'_mul]
        rw [show (fun j => (B j).val * (B j).inv) = 1 from funext fun j => (B j).val_inv]
        exact Matrix.blockDiagonal'_one,
      by
        rw [← Matrix.blockDiagonal'_mul]
        rw [show (fun j => (B j).inv * (B j).val) = 1 from funext fun j => (B j).inv_val]
        exact Matrix.blockDiagonal'_one⟩
  map_one' := Units.ext Matrix.blockDiagonal'_one
  map_mul' B C := Units.ext (Matrix.blockDiagonal'_mul (fun j => (B j).val) (fun j => (C j).val))

theorem dependentBlockDiagonalGL_val (B : ∀ j, GL (D j) R) :
    (dependentBlockDiagonalGL D B).val = Matrix.blockDiagonal' fun j => (B j).val := rfl

theorem dependentBlockDiagonalGL_red (red : R →+* k) (B : ∀ j, GL (D j) R) :
    Matrix.GeneralLinearGroup.map red (dependentBlockDiagonalGL D B) =
      dependentBlockDiagonalGL D (fun j => Matrix.GeneralLinearGroup.map red (B j)) := by
  apply Units.ext
  change (Matrix.blockDiagonal' (fun j => (B j).val)).map red =
    Matrix.blockDiagonal' (fun j => (B j).val.map red)
  exact Matrix.blockDiagonal'_map (fun j => (B j).val) red (map_zero red)

theorem dependentBlockDiagonalGL_mulVec (B : ∀ j, GL (D j) R) (x : (Σ j, D j) → R)
    (j : J) (i : D j) :
    ((dependentBlockDiagonalGL D B).val *ᵥ x) ⟨j, i⟩ =
      ((B j).val *ᵥ fun a => x ⟨j, a⟩) i := by
  rw [dependentBlockDiagonalGL_val, Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp only [Matrix.blockDiagonal'_apply_eq, Matrix.mulVec, dotProduct]
  · intro j' _ hne
    simp only [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hne), zero_mul, Finset.sum_const_zero]
  · exact fun h => (h (Finset.mem_univ j)).elim

theorem dependentBlockDiagonalGL_det (B : ∀ j, GL (D j) R) :
    GeneralLinearGroup.det (dependentBlockDiagonalGL D B) =
      ∏ j, GeneralLinearGroup.det (B j) := by
  let e := Fintype.equivFin J
  let : LinearOrder J := LinearOrder.lift' e e.injective
  apply Units.ext
  change (dependentBlockDiagonalGL D B).val.det = ↑(∏ j, GeneralLinearGroup.det (B j))
  rw [dependentBlockDiagonalGL_val, Units.coe_prod]
  rw [(Matrix.blockTriangular_blockDiagonal' (fun j => (B j).val)).det_fintype]
  refine Finset.prod_congr rfl fun j _ => ?_
  let e' : {a : Σ j, D j // a.fst = j} ≃ D j :=
    { toFun := fun a => a.property ▸ a.val.snd
      invFun := fun i => ⟨⟨j, i⟩, rfl⟩
      left_inv := by rintro ⟨⟨j', i⟩, h⟩; cases h; rfl
      right_inv := fun _ => rfl }
  change ((Matrix.blockDiagonal' fun i => (B i).val).toSquareBlock Sigma.fst j).det = (B j).val.det
  rw [← Matrix.det_reindex_self e'.symm (B j).val]
  apply congrArg Matrix.det
  ext ⟨⟨i, x⟩, hx⟩ ⟨⟨i', y⟩, hy⟩
  cases hx
  cases hy
  exact Matrix.blockDiagonal'_apply_eq (fun j => (B j).val) _ _ _

/-- Simultaneously assemble the actual block homomorphisms. -/
def dependentBlockDiagonalLift (B : ∀ j, G →* GL (D j) R) : G →* GL (Σ j, D j) R :=
  (dependentBlockDiagonalGL D).comp
    { toFun := fun g j => B j g
      map_one' := funext fun j => map_one (B j)
      map_mul' := fun g h => funext fun j => map_mul (B j) g h }

variable [TopologicalSpace R] [TopologicalSpace G] [IsTopologicalGroup G]

theorem dependentBlockDiagonalGL_continuous (B : ∀ j, G →* GL (D j) R)
    (hB : ∀ j, Continuous (B j)) :
    Continuous (dependentBlockDiagonalLift D B) := by
  let f := dependentBlockDiagonalLift D B
  have hval : Continuous (fun g : G => (f g).val) := by
    apply continuous_pi
    rintro ⟨j, a⟩
    apply continuous_pi
    rintro ⟨l, b⟩
    by_cases h : j = l
    · subst l
      change Continuous (fun g => (Matrix.blockDiagonal' (fun j' => (B j' g).val)) ⟨j, a⟩ ⟨j, b⟩)
      simp only [Matrix.blockDiagonal'_apply_eq]
      have hV : Continuous (fun M : GL (D j) R => (M.val : Matrix (D j) (D j) R)) :=
        Units.continuous_val
      have hRow : Continuous (fun M : Matrix (D j) (D j) R => M a) := continuous_apply a
      have hCol : Continuous (fun x : D j → R => x b) := continuous_apply b
      exact hCol.comp (hRow.comp (hV.comp (hB j)))
    · change Continuous (fun g => (Matrix.blockDiagonal' (fun j' => (B j' g).val)) ⟨j, a⟩ ⟨l, b⟩)
      simpa only [Matrix.blockDiagonal'_apply_ne _ _ _ h] using (continuous_const : Continuous (fun _ : G => (0 : R)))
  exact Units.continuous_iff.mpr ⟨hval,
    (hval.comp continuous_inv).congr (fun g => congrArg Units.val (map_inv f g))⟩

#print axioms dependentBlockDiagonalGL_red
#print axioms dependentBlockDiagonalGL_mulVec
#print axioms dependentBlockDiagonalGL_det
#print axioms dependentBlockDiagonalGL_continuous

end LiftingCharZero.CHT
