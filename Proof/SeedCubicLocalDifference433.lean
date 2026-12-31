module

public import SeedCubicTwist433

@[expose] public section


/-! Local discrepancies are obtained by reading the actual quotient
(local integral plan modulo π³) times (tested representation) inverse.
The resulting degree-one cocycle is unique before passing to cohomology. -/
noncomputable section
namespace LiftingAudit.SeedLocalCorrection
open Matrix GroundTheory.ProfCoh CategoryTheory
attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 1100000
variable {O I G : Type} [CommRing O] [IsDomain O] [Fintype I] [DecidableEq I]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : O) (hπ : π ≠ 0)
local notation "R" d:arg => PrincipalAdicQuotient π d
local notation "C" => GL I (R 3)
local notation "T" => principalTraceZero I (R 1)
local notation "red" d:arg => GeneralLinearGroup.map (n := I) (principalAdicReduce π (of_decide_eq_true rfl : d ≤ 3))
local notation "exp" => principalTraceZeroExp π (ι := I) 2 1 (Nat.le_succ 1)
local notation "E" x:arg => exp (Multiplicative.ofAdd x)
variable (P Q : G →* C) [hp : Fact (IsLocallyConstant P)] [hq : Fact (IsLocallyConstant Q)]
local notation "A" => traceZeroRep ((red 1).comp P)
local instance : IsDiscreteRep A := traceZeroRep_isDiscrete _ (hp.out.comp (red 1))
variable (same₂ : ∀ g, (red 2) (Q g) = (red 2) (P g))
  (sameDet : ∀ g, GeneralLinearGroup.det (Q g) = GeneralLinearGroup.det (P g))
local notation "read" => Function.invFun (fun x : T => E x)
local notation "d" g:arg => read (Q g * (P g)⁻¹)

include hπ same₂ sameDet in
omit hp hq [TopologicalSpace G] [IsTopologicalGroup G] in
theorem cubicDifference_read433 (g : G) : E (d g) = Q g * (P g)⁻¹ := by
  have h₂ : (red 2) (Q g * (P g)⁻¹) = 1 := by rw [map_mul,map_inv,same₂,mul_inv_cancel]
  have hD : GeneralLinearGroup.det (Q g * (P g)⁻¹) = 1 := by rw [map_mul,map_inv,sameDet,mul_inv_cancel]
  obtain ⟨x,hx⟩ := principalTraceZeroExp_exists π hπ 2 1 (Nat.le_succ 1) _ h₂ hD
  exact Function.invFun_eq (f := fun x : T => E x) ⟨x,hx⟩

include hπ same₂ sameDet in
omit hp hq [TopologicalSpace G] [IsTopologicalGroup G] in
theorem cubicDifference_crossed433 (g h : G) : d (g*h) = d g + (A).ρ g (d h) := by
  change (Multiplicative.ofAdd (d (g*h)) : Multiplicative T) =
    Multiplicative.ofAdd (d g) * Multiplicative.ofAdd ((A).ρ g (d h))
  apply principalTraceZeroExp_injective π hπ 2 1 (Nat.le_succ 1)
  rw [map_mul exp,cubicDifference_read433 π hπ P Q same₂ sameDet,
    cubicDifference_read433 π hπ P Q same₂ sameDet g,map_mul Q,map_mul P,_root_.mul_inv_rev]
  have hc : P g * E (d h) * (P g)⁻¹ = E ((A).ρ g (d h)) :=
    (mul_inv_eq_iff_eq_mul).mpr (cubicExp_cross433 π P g (d h))
  rw [← hc,cubicDifference_read433 π hπ P Q same₂ sameDet h]
  group

include hπ same₂ sameDet in
def cubicDifference433 : cocycles A 1 :=
  degreeOneCocycleOfCrossedHom A (fun g => d g)
    ((hq.out.mul (hp.out.comp Inv.inv)).comp read)
    (cubicDifference_crossed433 π hπ P Q same₂ sameDet)

include hπ same₂ sameDet in
theorem cubicDifference_realizes433 (g : G) :
    E (degreeOneCocycleValue A (cubicDifference433 π hπ P Q same₂ sameDet) g) * P g = Q g := by
  unfold cubicDifference433
  rw [degreeOneCocycleOfCrossedHom_value,cubicDifference_read433 π hπ P Q same₂ sameDet]
  group

#print axioms cubicDifference_read433
#print axioms cubicDifference433
#print axioms cubicDifference_realizes433
end LiftingAudit.SeedLocalCorrection
end
