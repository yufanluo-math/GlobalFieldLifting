module

public import NewProof.SelmerExpansion
public import NewProof.SelmerRamification

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# One seed on every ramification quotient

We start with one lifted matrix representation on the absolute
group, supported on S₀ along with the two external characters.
The matrix and both characters descend to every larger quotient.
-/

noncomputable section
namespace NewProof.Selmer.Triples.Setup
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8500
set_option maxHeartbeats 270000
set_option synthInstance.maxHeartbeats 32000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}

structure FixedSeed (A : Setup δ J π i c) (X : Places Γ L) (S₀ : Finset Place) where
  data : A.Source Γ
  matrix : X.Supported S₀ data.seed.P
  det : X.Supported S₀ data.seed.d
  cyclo : X.Supported S₀ data.seed.u

namespace FixedSeed
variable (F : A.FixedSeed X S₀) (h : S₀ ⊆ S)

omit [IsTopologicalGroup Γ] [IsTopologicalRing R] in
lemma label_lc : IsLocallyConstant F.data.seed.d :=
  (IsLocallyConstant.of_discrete (id : D → D)).comp_continuous F.data.hd

omit [IsTopologicalGroup Γ] [IsTopologicalRing R] [DiscreteTopology D] in
lemma cyc_closed : IsClosed (F.data.seed.u.ker : Set Γ) :=
  isClosed_singleton.preimage F.data.hu

def onSupport (h : S₀ ⊆ S) : A.Source (X.group S) where
  seed := {
    irred := A.target.irred
    pos := F.data.seed.pos
    P := X.descend S F.data.seed.P (F.data.lc.isClosed_fiber 1)
      (fun v hv => F.matrix v (mt (@h v) hv))
    d := X.descend S F.data.seed.d (F.label_lc.isClosed_fiber 1)
      (fun v hv => F.det v (mt (@h v) hv))
    u := X.descend S F.data.seed.u F.cyc_closed
      (fun v hv => F.cyclo v (mt (@h v) hv))
    det := by
      intro x
      obtain ⟨g,rfl⟩ := (X.quotient S).surjective x
      exact F.data.seed.det g
    joint := by
      apply F.data.seed.joint.trans
      apply SetLike.ext
      intro y
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨X.proj S x,rfl⟩
      · rintro ⟨x,rfl⟩
        obtain ⟨g,rfl⟩ := (X.quotient S).surjective x
        exact ⟨g,rfl⟩
    full := by
      intro B hb det
      obtain ⟨g,hg,hd,hu⟩ := F.data.seed.full B hb det
      exact ⟨X.proj S g,hg,hd,hu⟩
  }
  lc := X.descend_lc S F.data.seed.P F.data.lc (fun v hv => F.matrix v (mt (@h v) hv))
  hd := X.descend_cont S F.data.seed.d (F.label_lc.isClosed_fiber 1) F.data.hd
    (fun v hv => F.det v (mt (@h v) hv))
  hu := X.descend_cont S F.data.seed.u F.cyc_closed F.data.hu
    (fun v hv => F.cyclo v (mt (@h v) hv))

omit [IsTopologicalRing R] in
lemma on_matrix (x : Γ) : (F.onSupport h).seed.P (X.proj S x) = F.data.seed.P x := rfl
omit [IsTopologicalRing R] in
lemma on_det (x : Γ) : (F.onSupport h).seed.d (X.proj S x) = F.data.seed.d x := rfl
omit [IsTopologicalRing R] in
lemma on_cyclo (x : Γ) : (F.onSupport h).seed.u (X.proj S x) = F.data.seed.u x := rfl

def expand (sub : S ⊆ T) : (F.onSupport h).Expansion (F.onSupport (h.trans sub)) where
  q := X.forget sub
  quot := X.forget_quotient sub
  matrix := by
    intro x
    obtain ⟨g,rfl⟩ := (X.quotient T).surjective x
    rw [X.forget_proj, F.on_matrix, F.on_matrix]
  determinant := by
    intro x
    obtain ⟨g,rfl⟩ := (X.quotient T).surjective x
    rw [X.forget_proj, F.on_det, F.on_det]
  cyclotomic := by
    intro x
    obtain ⟨g,rfl⟩ := (X.quotient T).surjective x
    rw [X.forget_proj, F.on_cyclo, F.on_cyclo]

#print axioms onSupport
#print axioms expand
end FixedSeed
end NewProof.Selmer.Triples.Setup
