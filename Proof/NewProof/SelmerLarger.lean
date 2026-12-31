module

public import NewProof.SelmerSiteCount
public import NewProof.SelmerAuxiliary

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Inserting a chart and retaining all old lattices

The projection and its inertia kernel come from the absolute group.
A single equality of the chosen Frobenius on the old quotient suffices
for compatibility with the selected prime.
-/

noncomputable section
namespace NewProof.Selmer.Triples.Setup.FixedSeed.Cohomology
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 9000
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 55000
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
  (s : F.State kind a₀) (r : (C.patch s).Selected)
  [CompactSpace Γ]
  (hv : r.v ∉ S₀) (V : F.Chart kind a₀ r.v)
  (eq : X.localMap s.S r.v V.g (B.model r.v hv).φ = r.φ)

def enlarge : Patch.Enlargement r (C.patch (s.insertChart V)) where
  support := rfl
  E := F.expand s.sub (Finset.subset_insert r.v s.S)
  retained := by
    intro v z
    change X.localMap s.S v ((s.insertChart V).frame v) z = X.localMap s.S v (s.frame v) z
    rw [s.old_frame V v.property]
  conjugate := by
    intro z
    exact ⟨_,X.conjugate s.S r.v (s.frame r.v) ((s.insertChart V).frame r.v) z⟩
  φ := (B.model r.v hv).φ
  frob := by
    change X.localMap s.S r.v ((s.insertChart V).frame r.v) (B.model r.v hv).φ = r.φ
    rw [s.new_frame V r.outside,eq]
  τ := (B.model r.v hv).τ
  I := (B.model r.v hv).inQuotient ((s.insertChart V).loc r.v)
    ((s.insertChart V).cont r.v) (X.forget (Finset.subset_insert r.v s.S))
    (Fact.out : p.Prime) (X.kernel_one r.v r.outside ((s.insertChart V).frame r.v))
  tau := rfl

lemma unchanged (v : (C.patch s).S) :
    ((C.patch s).cond v).map ((C.enlarge s r hv V eq).traceMap v) =
      (C.patch (s.insertChart V)).cond ((C.enlarge s r hv V eq).old v) := by
  apply (C.enlarge s r hv V eq).old_image (C.realization s) (C.realization (s.insertChart V)) v
  change (s.chart v v.property).family.lattice.Z =
    ((s.insertChart V).chart v (Finset.mem_insert_of_mem v.property)).family.lattice.Z
  rw [s.old_chart V v.property]

lemma fresh (tame : TameInFrame π A.W i c r.frame V.family.lattice.Z
    (B.model r.v hv).φ (B.model r.v hv).τ) :
    TameInFrame π A.W i c r.frame
      ((C.realization (s.insertChart V)).Z (C.enlarge s r hv V eq).new)
      (C.enlarge s r hv V eq).φ (C.enlarge s r hv V eq).τ := by
  change TameInFrame π A.W i c r.frame
    ((s.insertChart V).chart r.v (Finset.mem_insert_self _ _)).family.lattice.Z
    (B.model r.v hv).φ (B.model r.v hv).τ
  rw [s.new_chart V r.outside]
  exact tame

#print axioms enlarge
#print axioms unchanged
#print axioms fresh
end NewProof.Selmer.Triples.Setup.FixedSeed.Cohomology
