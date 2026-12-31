module

public import NewProof.SelmerFamilies
public import NewProof.SelmerCycleBridge

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# One family supplies both the local test and its realization

The local condition on the compact cone is the actual image of
the integral lattice, under the comparison of coefficient actions.
The section change therefore uses the very same family as the
one entering the global cardinality identities.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.Source.Families
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  {V : Type} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {P : A.Source G} {loc : ∀ v, L v →* G} {a₀ : ℕ}
  (F : P.Families loc a₀) (hloc : ∀ v, Continuous (loc v))

def support : Support π n G L where
  loc := loc
  family v := (F.localFamily v).members
  δ := δ.comp P.seed.d
  det v σ h x := ((F.localFamily v).det σ h x).trans (F.det v x)

def stage : F.support.Stage A.N where
  P := P.seed.P
  lc := P.lc
  det := P.seed.det
  mark v := ⟨_,(F.localFamily v).center,F.mark v⟩

omit [IsTopologicalRing R] in
include hloc in
theorem top : Support.ContinuousData F.support where
  loc := hloc
  δ := (continuous_of_discreteTopology (f := (δ : D → Rˣ))).comp P.hd
  family v := (F.localFamily v).continuous

omit [IsTopologicalRing R] [DiscreteTopology D] in
lemma fits (A : Setup δ J π i c) : A.W ≤ 2*A.W-1 := by
  have := A.target.width
  omega

abbrev window : Family π n G L A.W :=
  Support.fixedAction F.stage hloc ((fits A).trans A.size)

abbrev localReader (v : V) := F.reader hloc v A.W (fits A)

variable [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]

def bridge (v : V) : CycleBridge (F.window hloc) v (P.LocalT loc hloc A.W v) where
  e := matrixEquiv π A.W i
  equiv g x := P.matrix_action ((fits A).trans A.size) (loc v g) x

def conditions : Conditions (F.window hloc) := fun v =>
  (F.bridge hloc v).transport (F.localReader hloc v).embed.range

lemma cobound (v : V) (x : principalTraceZero n (Coeff π A.W)) :
    localD (F.window hloc) v x ∈ F.conditions hloc v :=
  (F.bridge hloc v).cobound _ (F.localReader hloc v).cobound x

lemma integral_rep (v : V) (w : F.conditions hloc v) :
    ∃ z : (F.lattice v).Z, ∀ g, (w.val.val g).val = Local.modCochain π A.W z.val g := by
  have h : (F.bridge hloc v).cycles.symm w.val ∈ (F.localReader hloc v).embed.range := w.property
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,rfl⟩ := layerProjection_surjective (V := (F.lattice v).Z) π A.W x
  have hw := (F.bridge hloc v).cycles.eq_symm_apply.mp hx
  refine ⟨z,fun g => ?_⟩
  erw [← hw]
  change (matrixEquiv π A.W i (layerProjection π A.W (integralValue (F.lattice v) g z))).val = _
  rw [matrix_mk]
  rfl

theorem realizes :
    Support.Realizes (F := F.window hloc) F.support a₀ (F.conditions hloc) := by
  intro v σ hs a ha high w
  obtain ⟨z,hz⟩ := F.integral_rep hloc v w
  obtain ⟨τ,hτ,corr⟩ := (F.localFamily v).correct σ hs a ((F.bound v).trans ha) A.W (fits A)
    z.val z.property
  exact ⟨τ,hτ,fun g => matrix_correction high corr g (w.val.val g) (hz g)⟩

abbrev localClass (v : V) : F.conditions hloc v →+ (P.LocalT loc hloc A.W v).H1 :=
  (F.bridge hloc v).asClass (F.localReader hloc v).embed.range

variable [Finite (ResidueField R)]

lemma identifies (fin : ∀ j, Finite (P.T j).H1) (v : V) (x : (P.LocalT loc hloc A.W v).H1) :
    x ∈ (F.lattices hloc fin).conditions.image A.W v ↔ ∃ z, F.localClass hloc v z = x := by
  have pos : 0 < A.W := by have := A.target.width; omega
  unfold System.LocalConditions.image
  erw [(F.lattices hloc fin).allowed A.W pos (fits A) v]
  change x ∈ (F.embed hloc A.W v).range.map (P.LocalT loc hloc A.W v).cl ↔ _
  erw [F.embed_eq hloc (fits A) v]
  exact (F.bridge hloc v).range_class _ x

#print axioms realizes
#print axioms identifies
end NewProof.Selmer.Triples.Setup.Source.Families
