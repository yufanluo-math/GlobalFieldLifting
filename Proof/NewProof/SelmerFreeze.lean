module

public import NewProof.SelmerAdded

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Termination at one fixed support

The input for each additional place is local data, a quotient of groups
and global reciprocity. The choice of place, cardinality calculation,
comparison and induction are all made inside the proof.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {Place : Type} [DecidableEq Place]
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]
  [Finite D] [CharP (ResidueField R) p]
  {State : Type*} {G : State → Type} [∀ a, Group (G a)] [∀ a, TopologicalSpace (G a)]
  [∀ a, IsTopologicalGroup (G a)] (M : ∀ a, A.Patch (G a) L)

def CanEnlarge : Prop :=
  ∀ a, ∀ s : (M a).Selected, ∃ b, ∃ U : Patch.Enlargement s (M b),
    U.Retains ∧ Nonempty U.AtAdded

/-- The same group index b is returned for all subsequent uses of
the vanishing. The cardinality bound uses the initial dual length. -/
theorem freeze (recip : ∀ a, (M a).Reciprocity) (extend : CanEnlarge M) (start : State) :
    ∃ b, (M start).S ⊆ (M b).S ∧ (∀ y ∈ (M b).Y, π ^ (A.W-1) • y = 0) ∧
      ((M b).S.card - (M start).S.card) * (A.W - 2*A.C) + len R (M b).Y ≤ len R (M start).Y := by
  by_cases stop : ∀ y ∈ (M start).Y, π ^ (A.W-1) • y = 0
  · exact ⟨start,Finset.Subset.refl _,stop,by simp⟩
  obtain ⟨s⟩ := (M start).select stop
  obtain ⟨a,U,retain,⟨B⟩⟩ := extend start s
  have loss := (U.lemma_10_6 B retain (recip a)).2.2.2
  have small := A.length
  have hu := s.hu
  have hw := s.hw
  have lt : len R (M a).Y < len R (M start).Y := by omega
  obtain ⟨b,sub,killed,bound⟩ := freeze recip extend a
  have incl : (M start).S ⊆ (M a).S := by
    rw [U.support]
    exact Finset.subset_insert _ _
  refine ⟨b,incl.trans sub,killed,?_⟩
  have add := Finset.card_le_card sub
  have each : (M a).S.card = (M start).S.card + 1 := by
    rw [U.support, Finset.card_insert_of_notMem s.outside]
  rw [show (M b).S.card - (M start).S.card = (M b).S.card - (M a).S.card + 1 by omega,
    Nat.add_mul,Nat.one_mul]
  omega
termination_by len R (M start).Y

#print axioms freeze
end NewProof.Selmer.Triples.Setup
