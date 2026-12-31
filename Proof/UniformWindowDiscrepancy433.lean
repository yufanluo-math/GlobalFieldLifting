module

public import SeedCubicLocalDifference433

@[expose] public section


/-! Native trace-zero discrepancy for any two finite-level representations
with the same determinant and the same reduction at depth a. -/
noncomputable section
namespace LiftingAudit.UniformUnramified
open Matrix GroundTheory.ProfCoh CategoryTheory
attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option hygiene false
set_option maxHeartbeats 1600000
variable {G O I : Type} [CommRing O] [IsDomain O] [Fintype I] [DecidableEq I]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (π : O) (hn : π≠0)
variable {a r : ℕ} (h : r≤a)
local notation "R" d:arg => PrincipalAdicQuotient π d
local notation "T" => principalTraceZero I (R r)
local notation "redA" => GeneralLinearGroup.map (n := I) (principalAdicReduce π (Nat.le_add_right a r))
local notation "redR" => GeneralLinearGroup.map (n := I) (principalAdicReduce π (Nat.le_add_left r a))
local notation "exp" => principalTraceZeroExp (ι := I) π a r h
local notation "E" x:arg => exp (Multiplicative.ofAdd x)
variable (P Q : G →* GL I (R (a+r))) [hp : Fact (IsLocallyConstant P)] [hq : Fact (IsLocallyConstant Q)]
local notation "A" => traceZeroRep ((redR).comp P)
local instance : IsDiscreteRep A := traceZeroRep_isDiscrete _ (hp.out.comp redR)

include hn in
theorem uniformWindowDiscrepancy433 (old : ∀ g, redA (Q g)=redA (P g))
    (det : ∀ g, GeneralLinearGroup.det (Q g)=GeneralLinearGroup.det (P g)) :
    ∃ c : cocycles A 1, ∀ g, E (degreeOneCocycleValue A c g)*P g=Q g := by
  let read := Function.invFun (fun x : T => E x)
  let d (g : G) := read (Q g*(P g)⁻¹)
  have realizes (g : G) : E (d g)=Q g*(P g)⁻¹ := by
    apply Function.invFun_eq (f := fun x : T => E x)
    exact principalTraceZeroExp_exists π hn a r h _ (by rw [map_mul,map_inv,old,mul_inv_cancel])
      (by rw [map_mul,map_inv,det,mul_inv_cancel])
  have cross (g t : G) : d (g*t)=d g+(A).ρ g (d t) := by
    change (Multiplicative.ofAdd (d (g*t)) : Multiplicative T)=Multiplicative.ofAdd (d g)*Multiplicative.ofAdd ((A).ρ g (d t))
    apply principalTraceZeroExp_injective π hn a r h
    rw [map_mul exp,realizes,realizes,map_mul Q,map_mul P,_root_.mul_inv_rev]
    have eq : P g*E (d t)*(P g)⁻¹=E ((A).ρ g (d t)) :=
      (mul_inv_eq_iff_eq_mul).mpr (principalMatrixExp_conjugation π a r h (P g) (d t).val)
    rw [← eq,realizes]
    group
  let c := degreeOneCocycleOfCrossedHom A d ((hq.out.mul (hp.out.comp Inv.inv)).comp read) cross
  exact ⟨c,fun g => by rw [show degreeOneCocycleValue A c g=d g from degreeOneCocycleOfCrossedHom_value _ _ _ _ _,realizes]; group⟩
include hn in
theorem uniformWindowDiscrepancyAtAction433 (r₀ : G →* GL I (R r)) [IsDiscreteRep (traceZeroRep r₀)]
    (res : ∀ g, redR (P g)=r₀ g) (old : ∀ g, redA (Q g)=redA (P g))
    (det : ∀ g, GeneralLinearGroup.det (Q g)=GeneralLinearGroup.det (P g)) :
    ∃ c : cocycles (traceZeroRep r₀) 1, ∀ g, E (degreeOneCocycleValue (traceZeroRep r₀) c g)*P g=Q g := by
  have eq : (redR).comp P=r₀ := MonoidHom.ext res
  subst r₀
  exact uniformWindowDiscrepancy433 π hn h P Q old det

#print axioms uniformWindowDiscrepancyAtAction433
#print axioms uniformWindowDiscrepancy433
end LiftingAudit.UniformUnramified
end
