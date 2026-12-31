module

public import TheFiniteCongruenceImagesOfTheResiduallyTrivialLocalGroupArePGroups433
public import LocalBoundariesAndCyclesAtEverySeedWidth433
public import Mathlib.GroupTheory.Index

@[expose] public section


noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option maxHeartbeats 1000000
variable (H : Type*) [Group H] [TopologicalSpace H] (p : ℕ)

/-- The kernel of the maximal pro-p quotient, described inside the actual
local group as the intersection of open normal subgroups of p-power index. -/
def originalKernelOfTheMaximalLocalProPQuotient433 : Subgroup H :=
  sInf {N : Subgroup H | N.Normal ∧ IsOpen (N:Set H) ∧ ∃ k : ℕ, N.index = p^k}

variable {H}
theorem originalProPKernelInEveryLocallyConstantPGroupReading433
    {P : Type*} [Group P] (f : H →* P) [Finite f.range] [Fact p.Prime]
    (lc : IsLocallyConstant f) (pg : IsPGroup p f.range) :
    originalKernelOfTheMaximalLocalProPQuotient433 H p ≤ f.ker := by
  apply sInf_le
  refine ⟨inferInstance,lc.isOpen_fiber 1,?_⟩
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp pg
  refine ⟨k,?_⟩
  rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv,hk]

variable {O I : Type} [CommRing O] [TopologicalSpace O] [Fintype I] [DecidableEq I] (π : O)
  [Fact p.Prime] [CharP (PrincipalAdicQuotient π 1) p] [∀ n:ℕ, Finite (PrincipalAdicQuotient π n)]
local notation "lev" n:arg => principalIntegralMatrixLevel433 (ι:=I) π n

theorem theOriginalLocalProPKernelKillsEveryIntegralRepresentationTrivialOnResidualMatrices433
    [IsHausdorff (principalAdicIdeal π) O] (adic : IsAdic (principalAdicIdeal π))
    (σ : H →* GL I O) (cs : Continuous σ) (residue : ∀ g, (lev 1) (σ g)=1) :
    originalKernelOfTheMaximalLocalProPQuotient433 H p ≤ σ.ker := by
  intro g hg
  have full (n : ℕ) : (lev (n+1)) (σ g)=1 :=
    originalProPKernelInEveryLocallyConstantPGroupReading433 p ((lev (n+1)).comp σ)
      (commonError_fullLift_reduction433 π adic σ cs (n+1))
      (theFiniteCongruenceImagesOfTheResiduallyTrivialLocalGroupArePGroups433 π p σ residue n) hg
  apply Units.ext
  ext i j
  apply (IsHausdorff.eq_iff_smodEq (I := principalAdicIdeal π)).mpr
  intro n
  have h : (lev n) (σ g)=1 :=
    (principalIntegralMatrixLevel_reduce433 π (Nat.le_succ n) (σ g)).symm.trans
      ((congrArg (GeneralLinearGroup.map (n:=I) (principalAdicReduce π (Nat.le_succ n))) (full n)).trans (map_one _))
  have entry := congrArg (fun m : GL I (PrincipalAdicQuotient π n) => m.val i j) h
  have eq : principalAdicMk π n ((σ g).val i j) = principalAdicMk π n ((1:GL I O).val i j) := by
    rw [←map_one (lev n)] at entry
    exact entry
  exact SModEq.sub_mem.mpr (by simpa only [smul_eq_mul,Ideal.mul_top] using Ideal.Quotient.eq.mp eq)
#print axioms originalProPKernelInEveryLocallyConstantPGroupReading433
#print axioms theOriginalLocalProPKernelKillsEveryIntegralRepresentationTrivialOnResidualMatrices433
end LiftingAudit
