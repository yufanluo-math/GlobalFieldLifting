module

public import MarkedToralPrincipalIncrement433
public import MarkedToralTraceDetector433

@[expose] public section


/-! Every residue-field parameter is realized by the stated integral
Frobenius multiplier, and its discrepancy is the same trace-zero matrix
which occurs in the local Tate formula. -/
noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option hygiene false
variable {k O I : Type*} [Field k] [CommRing O] [IsLocalRing O] [Fintype I] [DecidableEq I]

omit [IsLocalRing O] in
private theorem markedToral_residueDirection433 (π β : O) (e : PrincipalAdicQuotient π 1 ≃+* k)
    (i j : I) : e.toRingHom.mapMatrix (Matrix.single i i (principalAdicMk π 1 β) - Matrix.single j j (principalAdicMk π 1 β)) =
      (e (principalAdicMk π 1 β)) • (traceZeroDiagonalDifference433 (k := k) i j).val := by
  apply Matrix.ext
  intro x y
  change e ((Matrix.single i i (principalAdicMk π 1 β) - Matrix.single j j (principalAdicMk π 1 β)) x y) = _
  by_cases hi : i=x ∧ i=y <;> by_cases hj : j=x ∧ j=y <;>
    simp [Matrix.single, traceZeroDiagonalDifference433, hi, hj] <;> split_ifs <;> simp

theorem markedToral_originalIntegralFamily433 (π : O) (hπ : π ∈ IsLocalRing.maximalIdeal O)
    (e : PrincipalAdicQuotient π 1 ≃+* k) (d : ℕ) (i j : I) (hij : i≠j)
    (F : GL I O) (y : I → Oˣ) (Q : ℕ)
    (hrel : F*RegularFrobenius.diagonalUnit y*F⁻¹ = (RegularFrobenius.diagonalUnit y)^Q) (b : k) :
    ∃ (β : O) (s : Oˣ), let Z := markedToralPair433 i j s
      let Y := RegularFrobenius.diagonalUnit y
      let q := GeneralLinearGroup.map (n := I) (principalAdicMk π ((d+1)+1))
      let X := Matrix.single i i (principalAdicMk π 1 β) - Matrix.single j j (principalAdicMk π 1 β)
      e (principalAdicMk π 1 β) = b ∧ (s : O) = 1+π^(d+1)*β ∧
      (Z*F).val.det = F.val.det ∧ (Z*F)*Y*(Z*F)⁻¹ = Y^Q ∧
      q (Z*F)*(q F)⁻¹ = principalMatrixExp (ι := I) π (d+1) 1 (show 1 ≤ d+1 by omega) (Multiplicative.ofAdd X) ∧
      e.toRingHom.mapMatrix X = b • (traceZeroDiagonalDifference433 (k := k) i j).val := by
  obtain ⟨β,hβ⟩ := Ideal.Quotient.mk_surjective (e.symm b)
  have hb : e (principalAdicMk π 1 β) = b := by change e ((Ideal.Quotient.mk _) β) = b; rw [hβ, e.apply_symm_apply]
  obtain ⟨s,hs⟩ := markedToral_actualUnit433 π β hπ d
  have hMod := markedToral_modifyFrobenius433 i j s y F Q hrel
  refine ⟨β,s,hb,hs,hMod.1,hMod.2,?_,?_⟩
  · rw [map_mul, mul_assoc, mul_inv_cancel, mul_one]
    exact markedToral_principalBottomIncrement433 π d i j hij s β hs
  · rw [markedToral_residueDirection433 π β e i j, hb]

#print axioms markedToral_originalIntegralFamily433
end LiftingAudit
