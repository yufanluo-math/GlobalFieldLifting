module

public import GlobalProof.IntervalSource

@[expose] public section


/-!
# Changing one local condition while keeping the representation fixed

This is the variant of the number-field stopping argument for eigenvalue
gaps in an interval. The original proof is reused below with the target
hypothesis changed. No condition on the cardinality of the residue field
is used. The correction threshold is evaluated at the upper endpoint.
-/

/- Adapted from NewProof.SelmerSite. -/
-- Shared elaboration budget for the sections assembled in this module.
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 260000

noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.FixedSeed
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8500
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}

/-- Arithmetic degree data at the initial support. -/
structure Signature (S₀ : Finset Place) (kind : Place → PlaceKind) : Prop where
  degree : (∑ v ∈ S₀, (kind v).degree) = ∑ v ∈ S₀, (kind v).archDegree
  outside : ∀ v ∉ S₀, kind v = .finiteAway

/-- An individual place, with a chosen conjugate of its local map. -/
structure Chart (F : A.FixedSeed X S₀) (kind : Place → PlaceKind) (a₀ : ℕ) (v : Place) where
  g : Γ
  center : L v →* GL n R
  depth : ℕ
  bound : depth ≤ a₀
  family : Local.Family π (2*A.W-1) depth ((kind v).rank (Fintype.card n ^ 2 - 1)) center
  mark : ∀ z, F.data.seed.P (g * X.loc v z * g⁻¹) =
    GeneralLinearGroup.map (principalAdicMk π A.N) (center z)
  det : ∀ z, GeneralLinearGroup.det (center z) = δ (F.data.seed.d (g * X.loc v z * g⁻¹))

structure State (F : A.FixedSeed X S₀) (kind : Place → PlaceKind) (a₀ : ℕ) where
  S : Finset Place
  sub : S₀ ⊆ S
  chart : ∀ v ∈ S, F.Chart kind a₀ v

namespace State
variable (s : F.State kind a₀)

def initial (initial : ∀ v ∈ S₀, F.Chart kind a₀ v) : F.State kind a₀ :=
  ⟨S₀,Finset.Subset.refl _,initial⟩

abbrev group := X.group s.S
abbrev source := F.onSupport s.sub

omit [IsTopologicalRing R] [DiscreteTopology D] [IsTopologicalGroup Γ] [∀ v, IsTopologicalGroup (L v)] in
theorem signature (sig : Signature S₀ kind) :
    PlaceKind.signature (fun v : s.S => kind v) := by
  change (∑ v ∈ s.S.attach, (kind v).degree) = ∑ v ∈ s.S.attach, (kind v).archDegree
  rw [Finset.sum_attach s.S (fun v => (kind v).degree),
    Finset.sum_attach s.S (fun v => (kind v).archDegree)]
  have p : (∑ v ∈ S₀, (kind v).degree) = ∑ v ∈ s.S, (kind v).degree := by
    apply Finset.sum_subset s.sub
    intro v _ hv
    rw [sig.outside v hv]
    rfl
  have q : (∑ v ∈ S₀, (kind v).archDegree) = ∑ v ∈ s.S, (kind v).archDegree := by
    apply Finset.sum_subset s.sub
    intro v _ hv
    rw [sig.outside v hv]
    rfl
  exact p.symm.trans (sig.degree.trans q)

variable [DecidableEq Place]

def frame (v : Place) := if h : v ∈ s.S then (s.chart v h).g else 1

omit [IsTopologicalRing R] [DiscreteTopology D] [IsTopologicalGroup Γ] [∀ v, IsTopologicalGroup (L v)] in
lemma frame_mem {v : Place} (hv : v ∈ s.S) : s.frame v = (s.chart v hv).g := dif_pos hv

abbrev loc := restrictions X s.S s.frame
abbrev atPlace (v : s.S) := s.loc v
omit [IsTopologicalRing R] [DiscreteTopology D] [∀ v, IsTopologicalGroup (L v)] in
lemma cont (v : Place) : Continuous (s.loc v) := X.local_cont s.S v (s.frame v)
omit [IsTopologicalRing R] [DiscreteTopology D] [∀ v, IsTopologicalGroup (L v)] in
lemma continuous (v : s.S) : Continuous (s.atPlace v) := s.cont v

def families : s.source.Families (L := fun v : s.S => L v) s.atPlace a₀ where
  center v := (s.chart v v.property).center
  depth v := (s.chart v v.property).depth
  bound v := (s.chart v v.property).bound
  kind v := kind v
  localFamily v := (s.chart v v.property).family
  mark v z := by
    change F.data.seed.P (s.frame v * X.loc v z * (s.frame v)⁻¹) = _
    rw [s.frame_mem v.property]
    exact (s.chart v v.property).mark z
  det v z := by
    change _ = δ (F.data.seed.d (s.frame v * X.loc v z * (s.frame v)⁻¹))
    rw [s.frame_mem v.property]
    exact (s.chart v v.property).det z

abbrev frobenius (B : X.Arithmetic S₀ F.data.seed.u) := F.frobenius B s.sub s.frame

variable {v : Place} (C : F.Chart kind a₀ v)

def insertChart : F.State kind a₀ where
  S := insert v s.S
  sub := s.sub.trans (Finset.subset_insert _ _)
  chart w hw := if old : w ∈ s.S then s.chart w old else
    ((Finset.mem_insert.mp hw).resolve_right old).symm ▸ C

omit [IsTopologicalRing R] [DiscreteTopology D] [IsTopologicalGroup Γ] [∀ v, IsTopologicalGroup (L v)] in
lemma old_chart {w : Place} (hw : w ∈ s.S) :
    (s.insertChart C).chart w (Finset.mem_insert_of_mem hw) = s.chart w hw := by
  change (if old : w ∈ s.S then s.chart w old else _) = _
  rw [dif_pos hw]

omit [IsTopologicalRing R] [DiscreteTopology D] [IsTopologicalGroup Γ] [∀ v, IsTopologicalGroup (L v)] in
lemma new_chart (hv : v ∉ s.S) :
    (s.insertChart C).chart v (Finset.mem_insert_self _ _) = C := by
  change (if old : v ∈ s.S then s.chart v old else _) = _
  rw [dif_neg hv]

omit [IsTopologicalRing R] [DiscreteTopology D] [IsTopologicalGroup Γ] [∀ v, IsTopologicalGroup (L v)] in
lemma old_frame {w : Place} (hw : w ∈ s.S) :
    (s.insertChart C).frame w = s.frame w := by
  rw [(s.insertChart C).frame_mem (Finset.mem_insert_of_mem hw),s.old_chart,s.frame_mem hw]

omit [IsTopologicalRing R] [DiscreteTopology D] [IsTopologicalGroup Γ] [∀ v, IsTopologicalGroup (L v)] in
lemma new_frame (hv : v ∉ s.S) : (s.insertChart C).frame v = C.g := by
  rw [(s.insertChart C).frame_mem (Finset.mem_insert_self _ _),s.new_chart C hv]

end State
end NewProof.Selmer.Triples.IntervalSetup.FixedSeed
end

/- Adapted from NewProof.SelmerPatch. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type}
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]

/-- An arithmetic choice of local conditions and pairings. -/
structure Patch (A : IntervalSetup δ J π i c) (G : Type) [Group G] [TopologicalSpace G]
    {Place : Type} (L : Place → Type) [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] where
  S : Finset Place
  P : A.Source G
  loc : ∀ v, L v →* G
  cont : ∀ v, Continuous (loc v)
  data : P.Global (L := fun v : S => L v)
    (fun v : S => loc v) (fun v => cont v)
  frob : P.Frobenius S loc

namespace Patch
variable (M : A.Patch G L)

abbrev X := M.data.X A.W
abbrev Y := M.data.Y A.W
abbrev cond (v : M.S) := M.data.cond A.W v
abbrev pairing (v : M.S) := M.data.tate A.W v
abbrev traceRes (v : Place) := (M.P.T A.W).res (M.loc v) (M.cont v)
abbrev dualRes (v : Place) := (M.P.Y A.W).res (M.loc v) (M.cont v)
abbrev Selected := M.P.Selection M.S M.loc M.frob M.X M.Y

lemma mem_X (x : (M.P.T A.W).H1) : x ∈ M.X ↔ ∀ v : M.S, M.traceRes v x ∈ M.cond v := Iff.rfl

lemma mem_Y (y : (M.P.Y A.W).H1) :
    y ∈ M.Y ↔ ∀ v : M.S, M.dualRes v y ∈ perp (M.pairing v) (M.cond v) := Iff.rfl

/-- Global reciprocity on the two unrestricted H¹ groups. -/
def Reciprocity : Prop :=
  ∀ x : (M.P.T A.W).H1, ∀ y : (M.P.Y A.W).H1,
    ∑ v : M.S, (M.pairing v).pair (M.traceRes v x) (M.dualRes v y) = 0

variable [Finite D] [CharP (ResidueField R) p]

theorem select (live : ¬ ∀ y ∈ M.Y, π ^ (A.W-1) • y = 0) : Nonempty M.Selected := by
  have : Finite (M.P.T A.W).H1 := M.data.finiteT A.W
  have : Finite (M.P.Y A.W).H1 := M.data.finiteY A.W
  obtain ⟨x,hx,wx,y,hy,wy⟩ := simultaneous_classes π (A.W - 1) M.data.κ
    M.X M.Y M.data.balance live
  exact M.P.select M.S M.loc M.frob M.X M.Y x hx wx y hy wy

end Patch
end NewProof.Selmer.Triples.IntervalSetup
end

/- Adapted from NewProof.SelmerEnlargement. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Patch
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type} [DecidableEq Place]
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : A.Patch G L} {N : A.Patch H L} {s : M.Selected}

structure Enlargement (s : M.Selected) (N : A.Patch H L) where
  support : N.S = insert s.v M.S
  E : M.P.Expansion N.P
  retained : ∀ v : M.S, ∀ z, E.q (N.loc v z) = M.loc v z
  conjugate : ∀ z, ∃ g : G, E.q (N.loc s.v z) = g * M.loc s.v z * g⁻¹
  φ : L s.v
  frob : E.q (N.loc s.v φ) = s.φ
  τ : L s.v
  I : Inflation.Tame E.q p
  tau : N.loc s.v τ = I.τ

namespace Enlargement
variable (U : Enlargement s N)

def old (v : M.S) : N.S := ⟨v,by rw [U.support]; exact Finset.mem_insert_of_mem v.property⟩

def new : N.S := ⟨s.v,by rw [U.support]; exact Finset.mem_insert_self _ _⟩

lemma others (w : N.S) (h : w ≠ U.new) : ∃ v, U.old v = w := by
  have hv : w.val ∈ insert s.v M.S := (congrArg (fun S => w.val ∈ S) U.support).mp w.property
  rw [Finset.mem_insert] at hv
  exact ⟨⟨w,hv.resolve_left (fun e => h (Subtype.ext e))⟩,rfl⟩

abbrev T := U.E.primal A.W
abbrev D' := U.E.dual A.W

abbrev traceMap (v : M.S) := (U.T.localMap (M.loc v) (N.loc v)
  (M.cont v) (N.cont v) (U.retained v)).h1

abbrev dualMap (v : M.S) := (U.D'.localMap (M.loc v) (N.loc v)
  (M.cont v) (N.cont v) (U.retained v)).h1

lemma trace_square (v : M.S) (x : (M.P.T A.W).H1) :
    N.traceRes v (U.T.infl x) = U.traceMap v (M.traceRes v x) :=
  U.T.local_square (M.loc v) (N.loc v) (M.cont v) (N.cont v) (U.retained v) x

lemma dual_square (v : M.S) (y : (M.P.Y A.W).H1) :
    N.dualRes v (U.D'.infl y) = U.dualMap v (M.dualRes v y) :=
  U.D'.local_square (M.loc v) (N.loc v) (M.cont v) (N.cont v) (U.retained v) y

private lemma conj_trivial {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    (V : Action R G) (g h : G) (one : ∀ x, V.act h x = x) (x : V.M) :
    V.act (g*h*g⁻¹) x = x := by
  rw [map_mul,map_mul,map_inv]
  change V.act g (V.act h ((V.act g).symm x)) = x
  rw [one,LinearEquiv.apply_symm_apply]

include U in
lemma trivial_T (j : ℕ) (hj : j ≤ 2*A.W-1) (z : L s.v) (x : (N.P.T j).M) :
    (N.P.T j).act (N.loc s.v z) x = x := by
  apply U.E.trivial_primal
  obtain ⟨g,hg⟩ := U.conjugate z
  rw [hg]
  exact conj_trivial _ g _ (s.localT j hj z)

include U in
lemma trivial_D (j : ℕ) (hj : j ≤ 2*A.W-1) (z : L s.v) (x : (N.P.Y j).M) :
    (N.P.Y j).act (N.loc s.v z) x = x := by
  apply U.E.trivial_dual
  obtain ⟨g,hg⟩ := U.conjugate z
  rw [hg]
  exact conj_trivial _ g _ (s.localD j hj z)

omit [Finite (ResidueField R)] [IsTopologicalRing R] [DiscreteTopology D] in
lemma high (A : IntervalSetup δ J π i c) : A.W ≤ 2*A.W-1 := by
  have := A.target.width
  omega

abbrev tc := (N.P.T A.W).coordinates (N.loc s.v) (N.cont s.v) U.φ U.τ
    (U.trivial_T A.W (high A) U.φ) (U.trivial_T A.W (high A) U.τ)

abbrev dc := (N.P.Y A.W).coordinates (N.loc s.v) (N.cont s.v) U.φ U.τ
    (U.trivial_D A.W (high A) U.φ) (U.trivial_D A.W (high A) U.τ)

abbrev primalEval := (M.P.T A.W).eval s.φ s.trivialT

abbrev dualEval := U.D'.localization U.I (N.loc s.v U.φ) U.frob s.trivialD

lemma tc_infl (x : (M.P.T A.W).H1) :
    U.tc (N.traceRes s.v (U.T.infl x)) = (primalEval (s := s) x,0) := by
  have ht : U.T.q (N.loc s.v U.τ) = 1 := by
    rw [U.tau]
    exact U.D'.inertia_le U.I U.I.mem
  exact U.T.coordinates_infl _ (N.cont s.v) U.φ U.τ s.trivialT
    (U.trivial_T A.W (high A) U.φ) (U.trivial_T A.W (high A) U.τ) U.frob ht x

lemma dc_res (y : (N.P.Y A.W).H1) :
    U.dc (N.dualRes s.v y) = U.dualEval y := by
  obtain ⟨f,rfl⟩ := (N.P.Y A.W).d.range.mkQ_surjective y
  change (f.val (N.loc s.v U.φ),f.val (N.loc s.v U.τ)) = (f.val (N.loc s.v U.φ),f.val U.I.τ)
  rw [U.tau]

end Enlargement
end NewProof.Selmer.Triples.IntervalSetup.Patch
end

/- Adapted from NewProof.SelmerRetained. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Patch.Enlargement
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type} [DecidableEq Place]
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : A.Patch G L} {N : A.Patch H L} {s : M.Selected}
  (U : Enlargement s N)

/-- At each retained place the primal local condition is unchanged. -/
structure Retains : Prop where
  image : ∀ v : M.S, (M.cond v).map (U.traceMap v) = N.cond (U.old v)
  pairing : ∀ (v : M.S) x y,
    (N.pairing (U.old v)).pair (U.traceMap v x) (U.dualMap v y) =
      (M.pairing v).pair x y

def keep : Submodule R (N.P.Y A.W).H1 := selmer (fun v : M.S => N.dualRes v)
  (fun v => perp (N.pairing (U.old v)) (N.cond (U.old v)))

lemma keep_iff (y : (N.P.Y A.W).H1) : y ∈ U.keep ↔ ∀ v : M.S,
    N.dualRes v y ∈ perp (N.pairing (U.old v)) (N.cond (U.old v)) := Iff.rfl

lemma old_eq (h : U.Retains) : M.Y = U.keep.comap U.D'.infl := by
  ext y
  rw [M.mem_Y,Submodule.mem_comap,U.keep_iff]
  apply forall_congr'
  intro v
  rw [U.dual_square]
  exact transport_perp _ _ _ _ _ _ (h.image v) (h.pairing v) _

lemma new_iff (y : (N.P.Y A.W).H1) : y ∈ N.Y ↔
    y ∈ U.keep ∧ N.dualRes s.v y ∈ perp (N.pairing U.new) (N.cond U.new) := by
  rw [N.mem_Y,U.keep_iff]
  constructor
  · intro h
    exact ⟨fun v => h (U.old v),h U.new⟩
  · rintro ⟨h,h'⟩ v
    by_cases eq : v = U.new
    · subst v
      exact h'
    obtain ⟨w,rfl⟩ := U.others v eq
    exact h w

lemma orthogonal (h : U.Retains) (reciprocity : N.Reciprocity)
    (x : (M.P.T A.W).H1) (hx : x ∈ M.X) (y : (N.P.Y A.W).H1) (hy : y ∈ N.Y) :
    (N.pairing U.new).pair (N.traceRes s.v (U.T.infl x)) (N.dualRes s.v y) = 0 := by
  let sum (v : N.S) := (N.pairing v).pair (N.traceRes v (U.T.infl x)) (N.dualRes v y)
  apply reciprocity_at_one sum U.new (reciprocity _ _)
  intro v hv
  obtain ⟨w,rfl⟩ := U.others v hv
  apply ((N.mem_Y y).mp hy (U.old w))
  change N.traceRes w (U.T.infl x) ∈ N.cond (U.old w)
  rw [U.trace_square,← h.image]
  exact ⟨_,(M.mem_X x).mp hx w,rfl⟩

end NewProof.Selmer.Triples.IntervalSetup.Patch.Enlargement
end

/- Adapted from NewProof.SelmerAdded. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Patch.Enlargement
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type} [DecidableEq Place]
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {M : A.Patch G L} {N : A.Patch H L} {s : M.Selected}
  (U : Enlargement s N)

/-- Local conditions and coordinate expression of Tate pairing at
the extra prime. -/
structure AtAdded where
  tate : TamePairing (rootLine π A.W A.target.distinct s.frame)
    (beta π A.W A.target.distinct s.frame)
  image : (N.cond U.new).map U.tc =
    atTame (alpha π A.W i c s.frame) (rootLine π A.W A.target.distinct s.frame)
  coordinates : ∀ x y, tate.tate.pair (U.tc x) (U.dc y) = (N.pairing U.new).pair x y

lemma fresh_eq (B : U.AtAdded) : N.Y =
    U.keep ⊓ (perp B.tate.tate
      (atTame (alpha π A.W i c s.frame) (rootLine π A.W A.target.distinct s.frame))).comap
      U.dualEval := by
  ext y
  erw [U.new_iff,Submodule.mem_inf,Submodule.mem_comap,← U.dc_res y]
  exact and_congr_right' (transport_perp _ _ _ _ _ _ B.image B.coordinates _)

lemma paired_zero (B : U.AtAdded) (retain : U.Retains) (recip : N.Reciprocity)
    (x : (M.P.T A.W).H1) (hx : x ∈ M.X) (y : (N.P.Y A.W).H1) (hy : y ∈ N.Y) :
    B.tate.tate.pair (primalEval (s := s) x,0) (U.dualEval y) = 0 := by
  erw [← U.tc_infl x,← U.dc_res y,B.coordinates]
  exact U.orthogonal retain recip x hx y hy

variable [CharP (ResidueField R) p]

/-- Lemma 10.6 on the two actual Selmer groups for a selected
prime. The stronger additive inequality records that natural
subtraction cannot mask an out-of-range loss. -/
theorem lemma_10_6 (B : U.AtAdded) (retain : U.Retains) (recip : N.Reciprocity) :
    PrimeExtension π A.W A.C (TLayer n R π A.W) RationalCircle M.X M.Y N.Y ∧
    len R N.Y ≤ len R M.Y - (A.W - s.u - s.w) ∧
    len R M.Y - (A.W - s.u - s.w) < len R M.Y ∧
    len R N.Y + (A.W - s.u - s.w) ≤ len R M.Y := by
  have : Finite (Coeff π A.W) := finite_coeff A.target.irred _
  have : Finite (TLayer n R π A.W) := (M.P.primal M.data.finiteT).finite A.W
  have : Finite (N.P.Y A.W).H1 := N.data.finiteY A.W
  exact U.D'.comparison U.I (N.loc s.v U.φ) U.frob s.trivialD
    (alpha π A.W i c s.frame) B.tate M.X M.Y N.Y U.keep (primalEval (s := s))
    A.target.irred A.length (Source.equal_order i π A.W) (alphaSection π A.W A.target.distinct s.frame)
    (alpha_section A.target.distinct s.frame π A.W)
    (killed_by_residue_power A.target.irred (N.P.y_killed A.W))
    (U.old_eq retain) (U.fresh_eq B) (U.paired_zero B retain recip)
    s.hu s.hw s.imageT s.imageD

end NewProof.Selmer.Triples.IntervalSetup.Patch.Enlargement
end

/- Adapted from NewProof.SelmerFreeze. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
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

end NewProof.Selmer.Triples.IntervalSetup
end

/- Adapted from NewProof.SelmerSupportFamily. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Source.Families
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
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
lemma fits (A : IntervalSetup δ J π i c) : A.W ≤ 2*A.W-1 := by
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

end NewProof.Selmer.Triples.IntervalSetup.Source.Families
end

/- Adapted from NewProof.SelmerDuality. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup.Source.Families
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  {V : Type} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {P : A.Source G} {loc : ∀ v, L v →* G} {a₀ : ℕ}
  [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)] [Fintype V]
  [Finite (ResidueField R)] {hloc : ∀ v, Continuous (loc v)}
  (F : P.Families loc a₀) (M : P.Global loc hloc)

abbrev test (v : V) : F.conditions hloc v →+ (P.Y A.W).H1 →+ RationalCircle :=
  (((M.tate A.W v).pair.flip.comp
    ((P.Y A.W).res (loc v) (hloc v)).toAddMonoidHom).flip).comp (F.localClass hloc v)

/-- Compact Poitou–Tate at width W with transpose on the local
classes. The equivalence of the two zero tests permits either sign. -/
structure Duality where
  pair : (F.window hloc).H2c →+ (P.Y A.W).H1 →+ RationalCircle
  balanced : ∀ (r : R) x y, pair (principalAdicMk π A.W r • x) y = pair x (r • y)
  perfect : Function.Surjective pair.flip
  transpose : ∀ z y, pair (localBoundary (F.window hloc) (F.conditions hloc) z) y = 0 ↔
    ∑ v, F.test M v (z v) y = 0

theorem annihilator (agree : M.Z = F.lattices hloc M.finiteT) (y : (P.Y A.W).H1) :
    y ∈ M.Y A.W ↔ ∀ v z, F.test M v z y = 0 := by
  change (∀ v, (P.Y A.W).res (loc v) (hloc v) y ∈
    perp (M.tate A.W v) (M.Z.conditions.image A.W v)) ↔ _
  rw [agree]
  constructor
  · intro h v z
    exact h v _ ((F.identifies hloc M.finiteT v _).mpr ⟨z,rfl⟩)
  · intro h v x hx
    obtain ⟨z,rfl⟩ := (F.identifies hloc M.finiteT v x).mp hx
    exact h v z

def compact (agree : M.Z = F.lattices hloc M.finiteT) (dual : F.Duality M) :
    let _ := P.topAction
    let _ := P.topScalarTower
    CompactPairing (F := F.window hloc) (F.conditions hloc) (M.Y A.W) := by
  let _ := P.topAction
  let _ := P.topScalarTower
  exact {
    pair := dual.pair
    balanced := by
      intro r x y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
      exact dual.balanced a x y
    perfect := dual.perfect
    test := F.test M
    transpose := dual.transpose
    selmer := F.annihilator M agree
  }

theorem fixed [IsAdicComplete (principalAdicIdeal π) R]
    (agree : M.Z = F.lattices hloc M.finiteT) (dual : F.Duality M)
    (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1))
    (killed : ∀ y ∈ M.Y A.W, π ^ (A.W-1) • y = 0) :
    ∃ ρ : G →* GL n R, Continuous ρ ∧
      (∀ g, GeneralLinearGroup.det (ρ g) = δ (P.seed.d g)) ∧
      (∀ j, ∀ hj : j + (A.W-1) ≤ A.N, ∀ g,
        GeneralLinearGroup.map (principalAdicMk π j) (ρ g) =
          red π (show j ≤ A.N by omega) (P.seed.P g)) ∧
      ∀ v j, ∃ σ ∈ (F.localFamily v).members, ∀ x,
        GeneralLinearGroup.map (principalAdicMk π j) (ρ (loc v x)) =
          GeneralLinearGroup.map (principalAdicMk π j) (σ x) := by
  let _ := P.topAction
  let _ := P.topScalarTower
  exact Support.fixed_result A.target.irred.ne_zero i (F.top hloc) A.adic A.target.width prec
    F.stage (F.conditions hloc) (F.cobound hloc) (F.realizes hloc) (M.Y A.W)
    (F.compact M agree dual) killed

end NewProof.Selmer.Triples.IntervalSetup.Source.Families
end

/- Adapted from NewProof.SelmerIntegrated. -/
noncomputable section
namespace NewProof.Selmer.Triples.IntervalSetup
open Matrix LiftingAudit IsLocalRing NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : IntervalSetup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type}
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]
  [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]
  {a₀ : ℕ}

namespace Patch

/-- The compact pairing and the identification with the particular
lattice reduction used in the cardinality calculation. -/
structure Realization (M : A.Patch G L) (a₀ : ℕ) where
  families : M.P.Families (L := fun v : M.S => L v) (fun v => M.loc v) a₀
  aligned : M.data.Z = families.lattices (fun v => M.cont v) M.data.finiteT
  duality : families.Duality M.data
  reciprocity : M.Reciprocity

abbrev residual (M : A.Patch G L) : G →* GL n (ResidueField R) :=
  (GeneralLinearGroup.map (small A.target.irred M.P.seed.pos)).comp M.P.seed.P

omit [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)] in
lemma residue_of_reduction (M : A.Patch G L) (ρ : G →* GL n R)
    (reduction : ∀ j, ∀ hj : j + (A.W-1) ≤ A.N, ∀ g,
      GeneralLinearGroup.map (principalAdicMk π j) (ρ g) =
        red π (show j ≤ A.N by omega) (M.P.seed.P g)) (g : G) :
    GeneralLinearGroup.map (residue R) (ρ g) = M.residual g := by
  have le : 1+(A.W-1) ≤ A.N := by have := A.size; have := A.target.width; omega
  rw [← small_matrix A.target.irred (show 0 < 1 by decide) (ρ g),reduction 1 le g]
  apply GeneralLinearGroup.ext
  intro x y
  change small A.target.irred (show 0 < 1 by decide)
    (principalAdicReduce π (show 1 ≤ A.N by omega) ((M.P.seed.P g).val x y)) =
      small A.target.irred M.P.seed.pos ((M.P.seed.P g).val x y)
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective ((M.P.seed.P g).val x y)
  rw [← hz]
  rfl

end Patch

section
variable [IsAdicComplete (principalAdicIdeal π) R]
  [DecidableEq Place] [Finite D] [CharP (ResidueField R) p]
  {State : Type*} {H : State → Type} [∀ a, Group (H a)] [∀ a, TopologicalSpace (H a)]
  [∀ a, IsTopologicalGroup (H a)] (M : ∀ a, A.Patch (H a) L)
  (W : ∀ a, (M a).Realization a₀)

/-- The representation on the final quotient still agrees with the
fixed approximation at every width up to N−W+1. -/
theorem integral (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1))
    (extend : CanEnlarge M) (start : State) :
    ∃ b, (M start).S ⊆ (M b).S ∧
      ((M b).S.card - (M start).S.card) * (A.W - 2*A.C) + len R (M b).Y ≤ len R (M start).Y ∧
      ∃ ρ : H b →* GL n R, Continuous ρ ∧
        (∀ g, GeneralLinearGroup.det (ρ g) = δ ((M b).P.seed.d g)) ∧
        (∀ g, GeneralLinearGroup.map (residue R) (ρ g) = (M b).residual g) ∧
        (∀ j, ∀ hj : j + (A.W-1) ≤ A.N, ∀ g,
          GeneralLinearGroup.map (principalAdicMk π j) (ρ g) =
            red π (show j ≤ A.N by omega) ((M b).P.seed.P g)) ∧
        ∀ v j, ∃ σ ∈ ((W b).families.localFamily v).members, ∀ x,
          GeneralLinearGroup.map (principalAdicMk π j) (ρ ((M b).loc v x)) =
            GeneralLinearGroup.map (principalAdicMk π j) (σ x) := by
  obtain ⟨b,sub,killed,bound⟩ := freeze M (fun a => (W a).reciprocity) extend start
  obtain ⟨ρ,hρ,det,red,localMarks⟩ :=
    (W b).families.fixed (M b).data (W b).aligned (W b).duality prec killed
  exact ⟨b,sub,bound,ρ,hρ,det,(M b).residue_of_reduction ρ red,red,localMarks⟩

omit [IsTopologicalGroup G] in
include W in
/-- Inflate to a common source. Triviality at every specified
inertia element holds over the full integral ring. -/
theorem on_common_source (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1))
    (extend : CanEnlarge M) (start : State)
    (proj : ∀ a, G →* H a) (continuous : ∀ a, Continuous (proj a))
    (inertia : Place → Set G)
    (away : ∀ a, ∀ v ∉ (M a).S, ∀ g ∈ inertia v, proj a g = 1)
    (res : G →* GL n (ResidueField R)) (det : G →* Rˣ)
    (residual : ∀ a g, (M a).residual (proj a g) = res g)
    (fixed : ∀ a g, δ ((M a).P.seed.d (proj a g)) = det g) :
    ∃ S : Finset Place, (M start).S ⊆ S ∧
      (S.card - (M start).S.card) * (A.W - 2*A.C) ≤ len R (M start).Y ∧
      ∃ ρ : G →* GL n R, Continuous ρ ∧
        (∀ g, GeneralLinearGroup.det (ρ g) = det g) ∧
        (∀ g, GeneralLinearGroup.map (residue R) (ρ g) = res g) ∧
        ∀ v ∉ S, ∀ g ∈ inertia v, ρ g = 1 := by
  obtain ⟨b,sub,bound,ρ,hρ,det',red',_⟩ := integral M W prec extend start
  refine ⟨(M b).S,sub,(Nat.le_add_right _ _).trans bound,ρ.comp (proj b),hρ.comp (continuous b),
    fun g => (det' _).trans (fixed b g),fun g => (red' _).trans (residual b g),?_⟩
  intro v hv g hg
  rw [MonoidHom.comp_apply,away b v hv g hg,map_one]

end
end NewProof.Selmer.Triples.IntervalSetup
end
