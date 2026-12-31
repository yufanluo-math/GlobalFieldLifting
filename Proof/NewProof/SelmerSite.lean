module

public import NewProof.SelmerFrobenius
public import NewProof.SelmerFamilies

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The initial and enlarged systems of local families

A chart at each prime consists of a prolongation, one integral
center and a Section 9 family through that center. The marking
is checked back on the original absolute group. Inserting a prime
retains each earlier chart literally, including its lattice.
-/

noncomputable section
namespace NewProof.Selmer.Triples.Setup.FixedSeed
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8500
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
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

#print axioms families
#print axioms insertChart
end State
end NewProof.Selmer.Triples.Setup.FixedSeed
