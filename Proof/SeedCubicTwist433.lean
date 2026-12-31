module

public import PrincipalTraceZeroRep
public import DegreeOneNativeBottomImage
public import DegreeOneCrossedQuotient

@[expose] public section


/-! At the actual third congruence level, every continuous adjoint
one-cocycle twists a single tested representation without changing its
determinant or its reduction modulo the square of the uniformizer. -/
noncomputable section
namespace LiftingAudit.SeedLocalCorrection
open Matrix GroundTheory.ProfCoh CategoryTheory
attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1050000
variable {O I G : Type} [CommRing O] [Fintype I] [DecidableEq I] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (π : O)
local notation "R" d:arg => PrincipalAdicQuotient π d
local notation "C" => GL I (R 3)
local notation "T" => principalTraceZero I (R 1)
local notation "red" d:arg => GeneralLinearGroup.map (n := I) (principalAdicReduce π (of_decide_eq_true rfl : d ≤ 3))
local notation "exp" => principalTraceZeroExp π (ι := I) 2 1 (Nat.le_succ 1)
local notation "E" x:arg => exp (Multiplicative.ofAdd x)
variable (P : G →* C) [hp : Fact (IsLocallyConstant P)]
local notation "A" => traceZeroRep ((red 1).comp P)
local instance seedActionDiscrete : IsDiscreteRep A := traceZeroRep_isDiscrete _ (hp.out.comp (red 1))
local notation "zv" z:arg => degreeOneCocycleValue A z

omit [TopologicalSpace G] [IsTopologicalGroup G] hp in
theorem cubicExp_cross433 (g : G) (x : T) :
    P g * E x = E ((A).ρ g x) * P g := principalMatrixExp_conjugation π 2 1 (Nat.le_succ 1) (P g) x.val

theorem cubicValue_lc433 (z : cocycles A 1) : IsLocallyConstant (zv z) :=
  (isLocallyConstant_cocycleFun A z).comp_continuous
    (continuous_pi fun i : Fin 1 => by fin_cases i; exact continuous_id)

def cubicTwist433 (z : cocycles A 1) : G →* C where
  toFun g := E ((zv z) g) * P g
  map_one' := by
    have h := degreeOne_nativeCocycleValues_crossed z 1 1
    rw [one_mul,map_one] at h
    change _ = _ + (zv z) 1 at h
    have hv : (zv z) 1 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [hv,show E (0 : T) = 1 from map_one exp,map_one,mul_one]
  map_mul' g h := by
    rw [degreeOne_nativeCocycleValues_crossed,map_mul P]
    change exp ((Multiplicative.ofAdd ((zv z) g)) * Multiplicative.ofAdd ((A).ρ g ((zv z) h))) * _ = _
    rw [map_mul exp,mul_assoc,mul_assoc,← mul_assoc (P g),cubicExp_cross433]
    simp only [mul_assoc]

theorem cubicTwist_lc433 (z : cocycles A 1) :
    IsLocallyConstant (cubicTwist433 π P z : G → C) :=
  ((cubicValue_lc433 π P z).comp (fun x : T => E x)).mul hp.out

theorem cubicTwist_preserves433 [IsDomain O] (hπ : π ≠ 0) (z : cocycles A 1) (g : G) :
    (red 2) (cubicTwist433 π P z g) = (red 2) (P g) ∧
    GeneralLinearGroup.det (cubicTwist433 π P z g) = GeneralLinearGroup.det (P g) := by
  have h := principalTraceZeroExp_one π hπ 2 1 (Nat.le_succ 1) ((zv z) g)
  constructor
  · change (red 2) (E ((zv z) g) * P g) = _
    rw [map_mul,h.1,one_mul]
  · change GeneralLinearGroup.det (E ((zv z) g) * P g) = _
    rw [map_mul,h.2,one_mul]

#print axioms cubicExp_cross433
#print axioms cubicTwist433
#print axioms cubicTwist_lc433
#print axioms cubicTwist_preserves433
end LiftingAudit.SeedLocalCorrection
end
