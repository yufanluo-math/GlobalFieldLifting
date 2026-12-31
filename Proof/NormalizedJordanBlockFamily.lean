module

public import NormalizedTruncatedJordanFrobenius
public import TruncatedJordanMonomialShift

@[expose] public section


noncomputable section
set_option maxHeartbeats 3800000

namespace LiftingCharZero.TameJordan

open Matrix
open scoped MatrixGroups BigOperators

variable (R : Type*) [CommRing R] [Nontrivial R]
variable {B : Type*} [Fintype B] [DecidableEq B]
variable (len : B → ℕ)

omit [Nontrivial R] in
private theorem det_dependentBlockDiagonal (M : ∀ b : B, Matrix (Fin (len b)) (Fin (len b)) R) :
    (Matrix.blockDiagonal' M).det = ∏ b, (M b).det := by
  classical
  let e := Fintype.equivFin B
  let : LinearOrder B := LinearOrder.lift' e e.injective
  have hTri : (Matrix.blockDiagonal' M).BlockTriangular Sigma.fst := by
    intro a b hab
    exact Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_gt hab)
  rw [hTri.det_fintype]
  apply Finset.prod_congr rfl
  intro b _
  let fiber : Fin (len b) ≃ {i : Σ a : B, Fin (len a) // i.1 = b} :=
    { toFun := fun i => ⟨⟨b,i⟩,rfl⟩
      invFun := fun i => i.property ▸ i.val.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨_,_⟩,rfl⟩; rfl }
  rw [← Matrix.det_submatrix_equiv_self fiber]
  congr 1
  ext i j
  exact Matrix.blockDiagonal'_apply_eq M b i j

/-- The actual monomial frame for a finite family of Jordan blocks of
arbitrary lengths, including repeated lengths. -/
abbrev JordanMonomials := Σ b : B, Fin (len b)

/-- The literal direct sum of the actual truncated Jordan unipotents. -/
def unipotentJordanBlockFamily : Matrix (JordanMonomials len) (JordanMonomials len) R :=
  Matrix.blockDiagonal' (fun b => truncatedUnipotentMatrix R (len b))

/-- The genuine invertible normalized arithmetic substitution on every
block in the same literal monomial frame. -/
def normalizedJordanBlockFamily (Q : ℕ) (q₀ δ : Rˣ)
    (h : (((q₀ ^ 2 * δ : Rˣ) : R)) = (Q : R)) : GL (JordanMonomials len) R :=
  let U : (∀ b : B, Matrix (Fin (len b)) (Fin (len b)) R)ˣ :=
    { val := fun b => (normalizedFrobeniusSubstitution R (len b) Q q₀ δ h).val
      inv := fun b => ((normalizedFrobeniusSubstitution R (len b) Q q₀ δ h)⁻¹).val
      val_inv := funext fun b => (normalizedFrobeniusSubstitution R (len b) Q q₀ δ h).val_inv
      inv_val := funext fun b => (normalizedFrobeniusSubstitution R (len b) Q q₀ δ h).inv_val }
  Units.map (Matrix.blockDiagonal'RingHom (fun b => Fin (len b)) R).toMonoidHom U

/-- Exact determinant of the normalized block-diagonal arithmetic
Frobenius, with each Jordan block contributing its own exponent. -/
theorem normalizedJordanBlockFamily_det (Q : ℕ) (q₀ δ : Rˣ)
    (h : (((q₀ ^ 2 * δ : Rˣ) : R)) = (Q : R)) :
    GeneralLinearGroup.det (normalizedJordanBlockFamily R len Q q₀ δ h) =
      ∏ b, δ ^ (len b * (len b - 1) / 2) := by
  apply Units.ext
  change (Matrix.blockDiagonal' (fun b =>
    (normalizedFrobeniusSubstitution R (len b) Q q₀ δ h).val)).det = _
  rw [det_dependentBlockDiagonal, Units.coe_prod]
  apply Finset.prod_congr rfl
  intro b _
  exact congrArg Units.val (normalizedFrobeniusSubstitution_det R (len b) Q q₀ δ h)

/-- The exact Frobenius power relation in the original direct sum of
arbitrary monomial Jordan blocks. -/
theorem normalizedJordanBlockFamily_intertwines (Q : ℕ) (q₀ δ : Rˣ)
    (h : (((q₀ ^ 2 * δ : Rˣ) : R)) = (Q : R)) :
    (normalizedJordanBlockFamily R len Q q₀ δ h).val * unipotentJordanBlockFamily R len =
      unipotentJordanBlockFamily R len ^ Q * (normalizedJordanBlockFamily R len Q q₀ δ h).val := by
  let C := Matrix.blockDiagonal'RingHom (fun b => Fin (len b)) R
  let S := fun b : B => (normalizedFrobeniusSubstitution R (len b) Q q₀ δ h).val
  let U := fun b : B => truncatedUnipotentMatrix R (len b)
  change C S * C U = (C U) ^ Q * C S
  rw [← map_pow, ← map_mul, ← map_mul]
  congr 1
  funext b
  exact normalizedFrobeniusSubstitution_intertwines R (len b) Q q₀ δ h

#print axioms normalizedJordanBlockFamily_det
#print axioms normalizedJordanBlockFamily_intertwines

end LiftingCharZero.TameJordan
