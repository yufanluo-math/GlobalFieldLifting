module

public import NewProof.SelmerSiteTate
public import NewProof.SelmerChooseChart

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Enlargement from a fixed marked seed

Starting with one global seed and an arbitrary current chart system,
the selected prime comes with a prolongation and a compatible new
chart, with all earlier embeddings and lattices retained. The
enlargement hypothesis of the length descent is discharged here.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.FixedSeed.Cohomology
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 9500
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 60000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [DecidableEq Place]
  {B : X.Arithmetic S₀ F.data.seed.u} {sig : Signature S₀ kind}
  (C : F.Cohomology a₀ B sig)
  [CompactSpace Γ] [CharP (ResidueField R) p] [IsAdicComplete (principalAdicIdeal π) R]

theorem can_enlarge (t : C.Tate) (depth : A.tameDepth ≤ a₀) :
    CanEnlarge (G := fun s : F.State kind a₀ => s.group) C.patch := by
  intro s r
  obtain ⟨hv,g,eq⟩ := r.frob
  have matrix : F.data.seed.P (g * X.loc r.v (B.model r.v hv).φ * g⁻¹) =
      GeneralLinearGroup.map (principalAdicMk π A.N)
        (Mixed.frame (SpecialLinearGroup.toGL r.frame) (A.t (B.norm r.v : ℤ_[p]))) :=
    (congrArg s.source.seed.P eq).trans r.matrix
  have label : F.data.seed.d (g * X.loc r.v (B.model r.v hv).φ * g⁻¹) = 1 :=
    (congrArg s.source.seed.d eq).trans r.determinant
  obtain ⟨V,e,tame⟩ := chart_at B sig depth hv g r.frame r.adicNorm matrix label
  have h : X.localMap s.S r.v V.g (B.model r.v hv).φ = r.φ := by rw [e,eq]
  let U := C.enlarge s r hv V h
  exact ⟨s.insertChart V,U,C.retain t s r hv V h,⟨U.added (C.realization (s.insertChart V))
    (C.newLocal t s r hv V h) (C.fresh s r hv V h tame)⟩⟩

#print axioms can_enlarge
end NewProof.Selmer.Triples.Setup.FixedSeed.Cohomology
