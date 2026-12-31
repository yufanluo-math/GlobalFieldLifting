module

public import MarkedToralIntegralFrobenius433

@[expose] public section


/-! Reduction of the exact integral multiplier in the actual principal
quotient gives the bottom trace-zero matrix with the two specified entries. -/
noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option hygiene false
variable {O I : Type*} [CommRing O] [Fintype I] [DecidableEq I] (π : O) (d : ℕ)
local notation "m" => d+1
local notation "R" => PrincipalAdicQuotient π (m+1)
local notation "K" => PrincipalAdicQuotient π 1
local notation "pr" => principalAdicMk π (m+1)
local notation "res" => principalAdicMk π 1
local notation "Δ" => principalAdicShift π m 1
local notation "D" => principalMatrixShift (ι := I) π m 1

omit [Fintype I] [DecidableEq I] in
theorem markedToral_principalUnitAndInverse433 (s : Oˣ) (b : O) (hs : (s : O) = 1+π^m*b) :
    pr (s : O) = 1+Δ (res b) ∧ pr ((s⁻¹ : Oˣ) : O) = 1-Δ (res b) := by
  have h : pr (s : O) = 1+Δ (res b) := by rw [hs, map_add, map_one, principalAdicShift_mk]
  refine ⟨h,?_⟩
  have hz := principalAdicShift_mul_zero π (show 1 ≤ m by omega) (res b) (res b)
  have hp : (1+Δ (res b))*(1-Δ (res b)) = 1 := by linear_combination -hz
  calc
    pr ((s⁻¹ : Oˣ) : O) = pr ((s⁻¹ : Oˣ) : O) * ((1+Δ (res b))*(1-Δ (res b))) := by rw [hp,mul_one]
    _ = 1-Δ (res b) := by rw [← h, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

theorem markedToral_principalBottomIncrement433 (i j : I) (hij : i ≠ j) (s : Oˣ) (b : O)
    (hs : (s : O) = 1+π^m*b) :
    GeneralLinearGroup.map pr (markedToralPair433 i j s) =
      principalMatrixExp (ι := I) π m 1 (show 1 ≤ m by omega)
        (Multiplicative.ofAdd (Matrix.single i i (res b) - Matrix.single j j (res b))) := by
  obtain ⟨hpos,hneg⟩ := markedToral_principalUnitAndInverse433 π d s b hs
  apply Units.ext
  change (principalAdicMk π (m+1)).mapMatrix (Matrix.diagonal (fun x : I =>
      ((markedToralEntry433 i s x * markedToralEntry433 j s⁻¹ x : Oˣ) : O))) =
    1+D (Matrix.single i i (res b) - Matrix.single j j (res b))
  ext u v
  change pr ((Matrix.diagonal (fun x : I =>
      ((markedToralEntry433 i s x * markedToralEntry433 j s⁻¹ x : Oˣ) : O))) u v) =
    (1 : Matrix I I R) u v + Δ ((Matrix.single i i (res b) - Matrix.single j j (res b)) u v)
  by_cases huv : u = v
  · subst v
    by_cases hui : u = i
    · subst u
      simp [markedToralEntry433, hpos, 
        Matrix.single, hij, hij.symm]
    · by_cases huj : u = j
      · subst u
        simp [markedToralEntry433, hneg, 
          Matrix.single, hij, hij.symm, sub_eq_add_neg]
      · simp [markedToralEntry433,  Matrix.single,
          hui, Ne.symm hui, huj, Ne.symm huj]
  · have hu (t : I) : ¬ (t = u ∧ t = v) := fun h => huv (h.1.symm.trans h.2)
    simp [ Matrix.single, huv, hu]

#print axioms markedToral_principalUnitAndInverse433
#print axioms markedToral_principalBottomIncrement433
end LiftingAudit
