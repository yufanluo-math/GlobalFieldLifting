module

public import ReducedLatticeCoboundariesAndCycles433
public import BufferedObstructionDiagramAtTheProtectedJet433

@[expose] public section


noncomputable section
namespace LiftingAudit
open Matrix GroundTheory.ProfCoh
set_option Elab.async false
set_option quotPrecheck false
set_option hygiene false
variable {R I H G : Type} [CommRing R] [Fintype I] [DecidableEq I] [Group H] [Group G]
  (π : R) {m : ℕ} (P : G →* GL I (PrincipalAdicQuotient π m)) (φ : H →* G)
  (σ : H →* GL I R) (Z : Submodule R (H → principalTraceZero I R))
local notation "Seed" h:arg => (GeneralLinearGroup.map (principalAdicReduce π h)).comp P
local notation "Zr" r:arg => reducedLocalMatrixLattice433 π Z r

/-- All finite-width local coboundaries and literal cocycle identities on
the reductions of the given global seed come from its chosen integral
member at this same place. The uniform quantifier includes the two
terms of the coefficient sequence and its left residual term. -/
theorem localBoundariesAndCyclesAtEverySeedWidth433 (i : I)
    (same : ∀ x, P (φ x) = GeneralLinearGroup.map (principalAdicMk π m) (σ x))
    (cob : ∀ z : principalTraceZero I R, (fun x => (traceZeroRep σ).ρ x z - z) ∈ Z)
    (closed : ∀ z ∈ Z, ∀ g h, (traceZeroRep σ).ρ g (z h) - z (g*h) + z g=0) (r : ℕ) (h : r ≤ m) :
    (∀ z : principalTraceZero I (PrincipalAdicQuotient π r),
        (fun x => (traceZeroRep (Seed h)).ρ (φ x) z - z) ∈ Zr r) ∧
      ∀ z ∈ Zr r, ∀ g t, (traceZeroRep (Seed h)).ρ (φ g) (z t) - z (g*t) + z g=0 := by
  have maps (x : H) : (Seed h) (φ x) = GeneralLinearGroup.map (principalAdicMk π r) (σ x) := by
    change GeneralLinearGroup.map (principalAdicReduce π h) (P (φ x)) = _
    rw [same,←GeneralLinearGroup.map_comp_apply,←GeneralLinearGroup.map_comp]
    rfl
  have reads (g : H) (z : principalTraceZero I (PrincipalAdicQuotient π r)) :
      (traceZeroRep (Seed h)).ρ (φ g) z =
        (traceZeroRep ((GeneralLinearGroup.map (principalAdicMk π r)).comp σ)).ρ g z := by
    change traceZeroConjugation ((Seed h) (φ g)) z = traceZeroConjugation _ z
    rw [maps]
    rfl
  constructor
  · intro z
    simpa only [reads] using reducedLocalMatrixLattice_coboundaries433 π Z r σ i cob z
  · intro z hz g t
    rw [reads]
    exact reducedLocalMatrixLattice_cocycles433 π Z r σ closed ⟨z,hz⟩ g t

#print axioms localBoundariesAndCyclesAtEverySeedWidth433
end LiftingAudit
