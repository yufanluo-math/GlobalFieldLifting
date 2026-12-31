module

public import ReducedContinuousMatrixLatticeFunctions433
public import TraceZeroRepCoefficientSequence

@[expose] public section


/-! Reduction of the actual integral conjugation lattice supplies all
finite-coefficient coboundaries and retains the cocycle equation. -/
noncomputable section
namespace LiftingAudit
open Matrix CategoryTheory GroundTheory.ProfCoh
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxSynthPendingDepth 1
set_option quotPrecheck false
set_option hygiene false
variable {O I H : Type} [CommRing O] [Fintype I] [DecidableEq I] [Group H]
  (π : O) (Z : Submodule O (H → principalTraceZero I O)) (a : ℕ) (P : H →* GL I O)
local notation "f" => principalAdicMk π a
local notation "m" => traceZeroMap (ι := I) (f)
local notation "A" => traceZeroRep P
local notation "B" => traceZeroRep ((GeneralLinearGroup.map (f)).comp P)
local notation "Zₐ" => reducedLocalMatrixLattice433 π Z a

private theorem reducedLatticeIntertwines433 (x : principalTraceZero I O) (h : H) :
    (m) ((A).ρ h x) = (B).ρ h ((m) x) :=
  LinearMap.congr_fun ((traceZeroRepMap (f) P).hom.isIntertwining' h) x

theorem reducedLocalMatrixLattice_coboundaries433 (i₀ : I)
    (cob : ∀ x : principalTraceZero I O, (fun h => (A).ρ h x - x) ∈ Z)
    (x : principalTraceZero I (PrincipalAdicQuotient π a)) : (fun h => (B).ρ h x - x) ∈ (Zₐ) := by
  obtain ⟨y, rfl⟩ := (traceZeroMap_surjective (f) (Ideal.Quotient.mk_surjective) i₀) x
  refine ⟨⟨fun h => (A).ρ h y - y,cob y⟩,funext fun h => ?_⟩
  change (m) ((A).ρ h y-y) = _
  rw [map_sub,reducedLatticeIntertwines433]

theorem reducedLocalMatrixLattice_cocycles433
    (closed : ∀ z ∈ Z, ∀ g h, (A).ρ g (z h) - z (g*h) + z g = 0)
    (x : Zₐ) (g h : H) : (B).ρ g (x.val h) - x.val (g*h) + x.val g = 0 := by
  obtain ⟨y,eq⟩ := x.property
  let d := fun z : H → principalTraceZero I (PrincipalAdicQuotient π a) =>
    (B).ρ g (z h) - z (g*h) + z g
  refine (congrArg d eq).symm.trans ?_
  change (B).ρ g ((m) (y.val h)) - (m) (y.val (g*h)) + (m) (y.val g) = 0
  calc
    _ = (m) ((A).ρ g (y.val h) - y.val (g*h) + y.val g) := by
      rw [map_add, map_sub, reducedLatticeIntertwines433 π a P]
    _ = 0 := (congrArg (m) (closed y.val y.property g h)).trans (map_zero _)

#print axioms reducedLocalMatrixLattice_coboundaries433
#print axioms reducedLocalMatrixLattice_cocycles433
end LiftingAudit
end
