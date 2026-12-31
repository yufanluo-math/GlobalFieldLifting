module

public import TruncatedMatrixShiftTwist433

@[expose] public section


/-! The scalar twist and the adjoint action give one action on the
actual square matrix quotient. -/
noncomputable section

namespace TruncatedPolynomialCube433

open Matrix

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option quotPrecheck false

variable (k ι : Type*) [Field k] [Fintype ι] [DecidableEq ι]

local notation "Q" => SquareMatrixModScalars k ι
local notation "Mat" => Matrix ι ι (Square k)
local notation "mkQ" => squareMatrixModScalarsMk k ι
local notation "adj" => squareScalarAdjointAction k ι
local notation "scaleQ" => squareMatrixModScalarsScale433 k ι
local notation "sqC" => squareConstant k

theorem squareMatrixModScalarsScale_one433 (v : Q) : scaleQ 1 v = v := by
  obtain ⟨Z, rfl⟩ := QuotientAddGroup.mk'_surjective (squareMatrixScalars k ι) v
  change scaleQ 1 (mkQ Z) = mkQ Z
  rw [squareMatrixModScalarsScale_mk433, one_smul]

theorem squareMatrixModScalarsScale_mul433 (a b : Square k) (v : Q) :
    scaleQ (a * b) v = scaleQ a (scaleQ b v) := by
  obtain ⟨Z, rfl⟩ := QuotientAddGroup.mk'_surjective (squareMatrixScalars k ι) v
  change scaleQ (a * b) (mkQ Z) = scaleQ a (scaleQ b (mkQ Z))
  rw [squareMatrixModScalarsScale_mk433, squareMatrixModScalarsScale_mk433,
    squareMatrixModScalarsScale_mk433, smul_smul]

theorem squareMatrixModScalarsScale_commutes_adjoint433 (a : Square k) (g : GL ι (Square k)) (v : Q) :
    adj g (scaleQ a v) = scaleQ a (adj g v) := by
  obtain ⟨Z, rfl⟩ := QuotientAddGroup.mk'_surjective (squareMatrixScalars k ι) v
  change squareScalarAdjoint k ι g (scaleQ a (mkQ Z)) = scaleQ a
    (squareScalarAdjoint k ι g (mkQ Z))
  rw [squareMatrixModScalarsScale_mk433, squareScalarAdjoint_mk, squareScalarAdjoint_mk,
    squareMatrixModScalarsScale_mk433]
  have hMul : g.val * (a • Z) = a • (g.val * Z) := Matrix.mul_smul g.val a Z
  have hInv : (a • (g.val * Z)) * (g⁻¹).val = a • (g.val * Z * (g⁻¹).val) :=
    Matrix.smul_mul a (g.val * Z) (g⁻¹).val
  rw [hMul, hInv]

variable {G : Type*} [Group G]

def squareTwistedAdjointAction433 (χ : G →* kˣ) (s : G →* GL ι (Square k)) :
    G →* AddMonoid.End Q where
  toFun g := (scaleQ (sqC (χ g).val)).comp (adj (s g))
  map_one' := by
    apply AddMonoidHom.ext
    intro v
    change scaleQ (sqC (χ 1).val) (adj (s 1) v) = v
    rw [map_one χ, map_one s, map_one (adj)]
    change scaleQ (sqC 1) v = v
    rw [map_one, squareMatrixModScalarsScale_one433]
  map_mul' g h := by
    apply AddMonoidHom.ext
    intro v
    change scaleQ (sqC (χ (g * h)).val) (adj (s (g * h)) v) =
      scaleQ (sqC (χ g).val) (adj (s g) (scaleQ (sqC (χ h).val) (adj (s h) v)))
    rw [map_mul χ, Units.val_mul, map_mul, map_mul s, map_mul (adj),
      squareMatrixModScalarsScale_commutes_adjoint433]
    exact squareMatrixModScalarsScale_mul433 k ι _ _ (adj (s g) (adj (s h) v))

theorem squareTwistedAdjointAction_apply433 (χ : G →* kˣ) (s : G →* GL ι (Square k)) (g : G)
    (v : Q) : squareTwistedAdjointAction433 k ι χ s g v =
      scaleQ (sqC (χ g).val) (adj (s g) v) := rfl

theorem squareTwistedAdjointAction_trivial433 (χ : G →* kˣ) (s : G →* GL ι (Square k)) (g : G)
    (hχ : χ g = 1) (hs : s g = 1) : squareTwistedAdjointAction433 k ι χ s g = 1 := by
  apply AddMonoidHom.ext
  intro v
  change scaleQ (sqC (χ g).val) (adj (s g) v) = v
  rw [hχ, hs, map_one (adj)]
  change scaleQ (sqC 1) v = v
  rw [map_one, squareMatrixModScalarsScale_one433]

#print axioms squareMatrixModScalarsScale_commutes_adjoint433
#print axioms squareTwistedAdjointAction_apply433
#print axioms squareTwistedAdjointAction_trivial433

end TruncatedPolynomialCube433
