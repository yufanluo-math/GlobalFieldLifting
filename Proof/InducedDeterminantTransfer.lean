module

public import IntegralCosetMatrixInduction

@[expose] public section


noncomputable section
set_option maxHeartbeats 2600000

namespace LiftingCharZero.CHT

open Matrix
open scoped MatrixGroups BigOperators

variable {R k G I J : Type*} [CommRing R] [CommRing k] [Group G]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {H : Subgroup G} (frame : InductionCosetFrame H J)

/-- The fixed permutation-sign character of the actual induction frame,
viewed in the coefficient ring. -/
def inducedSignAt (R : Type*) [CommRing R] : G →* Rˣ :=
  (Units.map (Int.castRingHom R).toMonoidHom).comp (inducedBlockSign (I := I) frame.perm)

/-- Exact units-valued determinant transfer in the literal coset frame. -/
theorem induceMatrix_det_units (ρ : H →* GL I R) (g : G) :
    Matrix.GeneralLinearGroup.det (induceMatrixInCosetFrame frame ρ g) =
      inducedSignAt (I := I) frame R g * ∏ j, Matrix.GeneralLinearGroup.det
        (ρ (inductionCosetBlock frame g j)) := by
  apply Units.ext
  simp only [Units.val_mul, Units.coe_prod]
  change _ = ((↑(inducedBlockSign (I := I) frame.perm g) : ℤ) : R) * _
  exact induceMatrixInCosetFrame_det frame ρ g

/-- The exact signature correction when unit determinants are lifted by
a multiplicative scalar section, for every coefficient characteristic. -/
def inducedSignCorrection (θ : kˣ →* Rˣ) : G →* Rˣ :=
  inducedSignAt (I := I) frame R / (θ.comp (inducedSignAt (I := I) frame k))

/-- The signature correction is an actual quadratic character. -/
theorem inducedSignCorrection_pow_two (θ : kˣ →* Rˣ) (g : G) :
    inducedSignCorrection (I := I) frame θ g ^ 2 = 1 := by
  have hsign : inducedBlockSign (I := I) frame.perm g ^ 2 = 1 := by
    rcases Int.units_eq_one_or (inducedBlockSign (I := I) frame.perm g) with h | h
    · rw [h, one_pow]
    · rw [h, neg_one_sq]
  have hR : inducedSignAt (I := I) frame R g ^ 2 = 1 := by
    change ((Units.map (Int.castRingHom R).toMonoidHom) _) ^ 2 = 1
    rw [← map_pow, hsign, map_one]
  have hk : inducedSignAt (I := I) frame k g ^ 2 = 1 := by
    change ((Units.map (Int.castRingHom k).toMonoidHom) _) ^ 2 = 1
    rw [← map_pow, hsign, map_one]
  change (inducedSignAt (I := I) frame R g / θ (inducedSignAt (I := I) frame k g)) ^ 2 = 1
  rw [div_pow, hR, ← map_pow, hk, map_one, div_one]

/-- Assembly of scalar-lifted block determinants yields the scalar lift
of the actual induced residual determinant times the precise signature
correction. -/
theorem induceMatrix_det_transfer (θ : kˣ →* Rˣ) (ρ : H →* GL I R) (ρ₀ : H →* GL I k)
    (hdet : ∀ h, Matrix.GeneralLinearGroup.det (ρ h) = θ (Matrix.GeneralLinearGroup.det (ρ₀ h)))
    (g : G) : Matrix.GeneralLinearGroup.det (induceMatrixInCosetFrame frame ρ g) =
      inducedSignCorrection (I := I) frame θ g *
        θ (Matrix.GeneralLinearGroup.det (induceMatrixInCosetFrame frame ρ₀ g)) := by
  rw [induceMatrix_det_units, induceMatrix_det_units]
  simp only [hdet, ← map_prod, map_mul]
  change _ = (inducedSignAt (I := I) frame R g / θ (inducedSignAt (I := I) frame k g)) * _
  rw [← mul_assoc, div_mul_cancel]

#print axioms induceMatrix_det_units
#print axioms inducedSignCorrection_pow_two
#print axioms induceMatrix_det_transfer

end LiftingCharZero.CHT
