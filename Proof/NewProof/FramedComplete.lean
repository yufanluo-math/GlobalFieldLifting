module

public import NewProof.FramedContinuous
public import CompactNoetherianLocalIsAdic433
public import Mathlib.RingTheory.MvPowerSeries.Equiv

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Completeness of power series quotients with a residual point

Using the compactness argument of OriginalUnrestrictedFramedArtinFromFiniteGenerators433,
we isolate a statement that applies both before and after change of coefficients.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries IsLocalRing LiftingCharZero.PadicFixedDeterminant
open scoped MvPowerSeries.WithPiTopology

variable {S L σ : Type*} [CommRing S] [Field L] [Finite σ] [IsLocalRing S]
  [IsNoetherianRing S] [TopologicalSpace S] [IsTopologicalRing S] [CompactSpace S] [T2Space S]

theorem completeQuotient {I : Ideal (MvPowerSeries σ S)}
    (r : (MvPowerSeries σ S ⧸ I) →+* L) :
    let Q := MvPowerSeries σ S ⧸ I
    ∃ h : IsLocalRing Q, letI := h;
      IsNoetherianRing Q ∧ IsAdicComplete (maximalIdeal Q) Q ∧ IsAdic (maximalIdeal Q) := by
  let P := MvPowerSeries σ S
  let Q := P ⧸ I
  let q := Ideal.Quotient.mk I
  let : CompactSpace P := inferInstanceAs (CompactSpace ((σ →₀ ℕ) → S))
  let : Nontrivial Q := r.domain_nontrivial
  let : IsLocalRing Q := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let : IsNoetherianRing Q := isNoetherianRing_of_surjective P Q q Ideal.Quotient.mk_surjective
  let : IsClosed (I.toAddSubgroup : Set P) :=
    (Ideal.isCompact_of_fg (IsNoetherian.noetherian I)).isClosed
  let : T1Space Q := QuotientAddGroup.instT1Space (N := I.toAddSubgroup)
  let : UniformSpace Q := IsTopologicalAddGroup.rightUniformSpace Q
  let : IsUniformAddGroup Q := isUniformAddGroup_of_addCommGroup
  exact ⟨inferInstance, inferInstance, compactNoetherianLocal_isAdicComplete433 Q,
    compactNoetherianLocal_isAdic433 Q⟩

#print axioms completeQuotient
end NewProof.Framed
