module

public import NewProof.SelmerUnifiedDigits
public import NewProof.TemporaryTranspose

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A representative formula for the temporary-prime transpose

The ordinary compact representative can be normalized before
inflation without changing its class. A class in H¹ is inflated
from its genuine one-cocycle on the quotient.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NewProof.Temporary.PT NewProof.Temporary.PT.ByInertia NewProof.Inertia
open NewProof.Moving.Number GroundTheory.ProfCoh
set_option maxRecDepth 7800
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 72000
variable {G P B Γ I Q M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Γ] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Fintype I] [DecidableEq P] {X : Sites G P B} {t : I → B} {π : G →* Q}
    {m : ℕ} [AddCommGroup M] [Module (ZMod m) M] [TopologicalSpace M] [DiscreteTopology M]
    {σ : Q →* Γ} {ρ : Γ →* (M ≃ₗ[ZMod m] M)} {χ : Γ →* (ZMod m)ˣ}
    (H : ByInertia X (places X t) π) (lc : IsLocallyConstant σ)
local notation "A" => ZMod m
local notation "Z" => ordinaryZ H ρ lc
local notation "D" => cartier σ ρ χ lc
local notation "ω" => χ.comp (σ.comp π)
local instance : IsTopologicalAddGroup M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul (ZMod m) M := ⟨fun _ => continuous_of_discreteTopology⟩

abbrev tracedCup (z : Z) (y : (D).cycles) : cycles₃ X ω t :=
  cupCycle (lc.comp_continuous H.quotient.continuous) (H.pull_support σ)
    (H.normalizeInflate (ρ := ρ) lc z) (H.inflate (ρ := ρ) (χ := χ) lc y)

abbrev traceLocal (z : Z) (y : (D).cycles) (a : G → G → A)
    (ha : Fills X (places X t) ω (tracedCup H lc z y).val.1 a) (i : I) :
    scalarCycles ((ω).comp (X.decomp (t i)).subtype) :=
  ⟨restrict₂ X (t i) a + (tracedCup H lc z y).val.2 i,
    local_closed (tracedCup H lc z y).property ha i⟩

theorem traced_formula [NeZero m] (J : ScalarInvariants X ω)
    (T : TraceInputs X ω (extended J) t) (z : Z) (y : (D).cycles) {a : G → G → A}
    (ha : Fills X (places X t) ω (tracedCup H lc z y).val.1 a) :
    QZ.toAddCircle (H.transpose (ρ := ρ) lc T ((D).cl y) (diff H ρ lc |>.range.mkQ z)) =
      ∑ i, embed m (J (t i) ((scalarBoundaries _).mkQ (traceLocal H lc z y a ha i))) := by
  rw [transpose_apply,compactEquiv_apply,dualEquiv_apply,compactCup_mk]
  change embed m (T.trace ((boundaries₃ X ω t).mkQ (tracedCup H lc z y))) = _
  rw [T.class_formula (extended_induced J) _ ha,map_sum]

#print axioms traced_formula
end NewProof.Selmer.Unified
