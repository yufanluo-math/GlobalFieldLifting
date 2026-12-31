module

public import ActualJordanShiftInBlocks
public import JordanFrobeniusDiscrepancyLift

@[expose] public section


noncomputable section
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 500000

namespace LiftingCharZero.TameJordan

open Matrix TameJordanCentralizerDet
open scoped MatrixGroups

variable (R : Type*) [CommRing R] [Nontrivial R]
variable {n : ℕ} (m : Fin n → ℕ)

/-- The literal repeated Jordan unipotent as an actual matrix unit. -/
def repeatedJordanUnipotent : GL (Index m) R :=
  (IsNilpotent.isUnit_one_add ⟨n, repeatedJordanShift_pow R m⟩).unit

@[simp] theorem repeatedJordanUnipotent_val :
    (repeatedJordanUnipotent R m).val = 1 + shiftMatrix (m := m) 1 := IsUnit.unit_spec _

omit [Nontrivial R] in
private theorem constant_Jordan_unipotent (j : Fin n) :
    constantBlock (1 + shiftMatrix (m := m) 1) j = (1 : Matrix (Fin (m j)) (Fin (m j)) R) := by
  ext u v
  change (1 + shiftMatrix (R := R) (m := m) 1) ⟨⟨j,0⟩,u⟩ ⟨⟨j,0⟩,v⟩ = _
  rw [Matrix.add_apply]
  have hzero : shiftMatrix (R := R) (m := m) 1 ⟨⟨j,0⟩,u⟩ ⟨⟨j,0⟩,v⟩ = 0 := by
    unfold shiftMatrix
    change (if (if h : ((0 : Fin (j.val + 1)).val + 1 < j.val + 1) then
      some (⟨⟨j,⟨(0 : Fin (j.val+1)).val + 1,h⟩⟩,v⟩ : Index m) else none) =
      some ⟨⟨j,0⟩,u⟩ then 1 else 0) = 0
    by_cases h : (0 : Fin (j.val + 1)).val + 1 < j.val + 1
    · simp only [dif_pos h, Option.some.injEq]
      rw [if_neg]
      intro he
      have hv := congrArg (fun x : Index m => x.1.2.val) he
      change 1 = 0 at hv
      exact Nat.one_ne_zero hv
    · rw [dif_neg h]
      simp
  rw [hzero, add_zero]
  by_cases h : u = v
  · subst v
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
  · have h' : (⟨⟨j,0⟩,u⟩ : Index m) ≠ ⟨⟨j,0⟩,v⟩ := fun he => h ((Sigma.mk.inj he).2.eq)
    rw [Matrix.one_apply_ne h', Matrix.one_apply_ne h]

/-- The integral multiplicity inertia generator has exact determinant one. -/
theorem repeatedJordanUnipotent_det :
    GeneralLinearGroup.det (repeatedJordanUnipotent R m) = 1 := by
  apply Units.ext
  change (repeatedJordanUnipotent R m).val.det = 1
  rw [repeatedJordanUnipotent_val]
  have hc : Commute (1 + shiftMatrix (R := R) (m := m) 1) (shiftMatrix (m := m) 1) :=
    (Commute.one_left _).add_left (Commute.refl _)
  rw [det_of_commutes_with_jordanShift _ hc]
  simp only [constant_Jordan_unipotent R m, Matrix.det_one, one_pow, Finset.prod_const_one]

/-- The integral inertia generator reduces to the very same Jordan
matrix, with the same original block indexing. -/
theorem repeatedJordanUnipotent_map {k : Type*} [Field k] (f : R →+* k) :
    GeneralLinearGroup.map f (repeatedJordanUnipotent R m) = repeatedJordanUnipotent k m := by
  apply Units.ext
  change f.mapMatrix (repeatedJordanUnipotent R m).val = (repeatedJordanUnipotent k m).val
  rw [repeatedJordanUnipotent_val, repeatedJordanUnipotent_val, map_add, map_one, map_JordanShift]

#print axioms repeatedJordanUnipotent_val
#print axioms repeatedJordanUnipotent_det
#print axioms repeatedJordanUnipotent_map

end LiftingCharZero.TameJordan
