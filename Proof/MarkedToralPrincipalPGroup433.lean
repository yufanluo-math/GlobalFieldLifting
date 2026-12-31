module

public import MarkedToralPlanDiscrepancy433
public import Mathlib.RingTheory.Filtration

@[expose] public section


/-! For arbitrary matrix rank and either parity, reduction of a
residually trivial integral matrix has p-power order at every depth.
The integral DVR is separated by these same finite levels. -/
noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option hygiene false
variable {O I k : Type} [CommRing O] [Fintype I] [DecidableEq I] [Field k]
  (π : O) (p : ℕ) [CharP k p] (e : PrincipalAdicQuotient π 1 ≃+* k)
local notation "pr" => fun (m : ℕ) => GeneralLinearGroup.map (n := I) (principalAdicMk π m)

include e in
theorem markedToral_principalPower433 (U : GL I O) (hu : (pr 1) U=1) (m : ℕ) :
    ((pr (m+1)) U)^(p^m) = 1 := by
  induction m with
  | zero => simpa only [zero_add, pow_zero, pow_one] using hu
  | succ m ih =>
    let A := ((pr ((m+1)+1)) U) ^ (p^m)
    let f := GeneralLinearGroup.map (n := I) (principalAdicReduce π (Nat.le_add_right (m+1) 1))
    have hRed : f ((pr ((m+1)+1)) U) = (pr (m+1)) U := by apply Units.ext; apply Matrix.ext; intros; rfl
    have hA : f A = 1 := by rw [show f A = f ((pr ((m+1)+1)) U) ^ (p^m) by exact map_pow f _ _, hRed, ih]
    let ex := principalMatrixExp (ι := I) π (m+1) 1 (show 1 ≤ m+1 by omega)
    obtain ⟨X,hX⟩ := (principalMatrixExp_range π (m+1) 1 (show 1 ≤ m+1 by omega) A).mpr hA
    have hAnn : X^p = 1 := congrArg Multiplicative.ofAdd (markedToral_residueAnnihilated433 p π e X.toAdd)
    change ((pr ((m+1)+1)) U)^(p^(m+1)) = 1
    rw [pow_succ p m, pow_mul ((pr ((m+1)+1)) U) (p^m) p]
    change A^p=1
    change ex X=A at hX
    rw [← hX, ← map_pow, hAnn, map_one]

variable [IsDomain O] [IsDiscreteValuationRing O]

theorem markedToral_integralMatrixSeparated433 (hπ : Irreducible π) (U : GL I O)
    (hu : ∀ m : ℕ, (pr (m+1)) U=1) : U=1 := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply sub_eq_zero.mp
  let J := principalAdicIdeal π
  have hJ : J≠⊤ := by change Ideal.span ({π} : Set O)≠⊤; rw [← hπ.maximalIdeal_eq]; exact Ideal.IsPrime.ne_top'
  have hmem : U.val i j - (1 : Matrix I I O) i j ∈ ⨅ m : ℕ, J^m := by
    rw [Submodule.mem_iInf]
    intro m
    cases m with
    | zero => simp
    | succ m =>
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      change principalAdicMk π (m+1) (U.val i j - (1 : Matrix I I O) i j) = 0
      rw [map_sub]
      apply sub_eq_zero.mpr
      have he := congrArg (fun V : GL I (PrincipalAdicQuotient π (m+1)) => V.val i j) (hu m)
      have h1 := congrArg (fun V : Matrix I I (PrincipalAdicQuotient π (m+1)) => V i j) ((principalAdicMk π (m+1)).mapMatrix.map_one)
      exact he.trans h1.symm
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing J hJ] at hmem
  exact hmem

#print axioms markedToral_principalPower433
#print axioms markedToral_integralMatrixSeparated433
end LiftingAudit
