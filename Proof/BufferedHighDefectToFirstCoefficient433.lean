module

public import TraceZeroRepWidthMap
public import BufferedFixedSeedTower433

@[expose] public section


noncomputable section
namespace LiftingAudit
open Matrix CategoryTheory GroundTheory.ProfCoh
attribute [local instance 2000] Rep.hV2
set_option autoImplicit false
set_option quotPrecheck false
set_option hygiene false
set_option maxSynthPendingDepth 1

variable {R I G : Type} [CommRing R] [Fintype I] [DecidableEq I] [Group G]
  (π : R) {m t : ℕ} (b : ℕ) (wide : b+1 ≤ m) (ht : t ≤ m) (pos : 1 ≤ t)
  (P : G →* GL I (PrincipalAdicQuotient π m))
local notation "step" => GeneralLinearGroup.map (n := I) (principalAdicReduce π wide)
local notation "last" => GeneralLinearGroup.map (n := I) (principalAdicReduce π (Nat.le_add_left 1 b))
local notation "direct" => GeneralLinearGroup.map (n := I) (principalAdicReduce π (pos.trans ht))
local notation "high" => principalLowerAction π ht P
local notation "S" => principalTraceZeroRepSequence π b 1 ((step).comp P)
local notation "f" => principalLowerActionWidthMap π pos ht P

/-- The action on the first coefficient of the width-b+1 sequence
agrees with direct residual reduction of the original matrix layer. -/
theorem bufferedFirstCoefficientAction433 (g : G) (x : principalTraceZero I (PrincipalAdicQuotient π 1)) :
    (S).X₁.ρ g x = (principalLowerAction π (pos.trans ht) P).ρ g x := by
  change traceZeroConjugation ((last) ((step) (P g))) x = traceZeroConjugation ((direct) (P g)) x
  exact congrArg (fun A => traceZeroConjugation A x)
    (bufferedMatrixDrop433_comp (principalAdicIdeal π) (Nat.le_add_left 1 b) wide (P g))

/-- Map the actual high obstruction module directly to the first term
of the buffered sequence. The obstruction width t and the middle
coefficient width b+1 are independent. -/
def bufferedHighDefectToFirstCoefficient433 : (high) ⟶ (S).X₁ :=
  Rep.ofHom ⟨(f).hom.toLinearMap, fun g => LinearMap.ext fun x => by
    change (f).hom ((high).ρ g x) = (S).X₁.ρ g ((f).hom x)
    rw [bufferedFirstCoefficientAction433 π b wide ht pos P]
    exact Rep.hom_comm_apply (f) g x⟩

theorem bufferedHighDefectToFirstCoefficient_apply433 (x : principalTraceZero I (PrincipalAdicQuotient π t)) :
    (bufferedHighDefectToFirstCoefficient433 π b wide ht pos P).hom x =
      traceZeroMap (principalAdicReduce π pos) x := rfl

#print axioms bufferedFirstCoefficientAction433
#print axioms bufferedHighDefectToFirstCoefficient433
#print axioms bufferedHighDefectToFirstCoefficient_apply433
end LiftingAudit
