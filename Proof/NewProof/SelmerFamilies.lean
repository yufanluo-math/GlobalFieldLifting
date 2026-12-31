module

public import NewProof.SelmerReader
public import NewProof.SelmerGlobal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Reading the Section 9 families on the global cohomology systems

The local lattice is evaluated by reduction of its integral matrices.
The quotient embeddings, inclusion and reduction squares, coboundaries
and ranks for the two adjacent counts follow from the family data.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.Source
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing
set_option maxRecDepth 8500
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  {V : Type} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {P : A.Source G} {loc : ∀ v, L v →* G} {a₀ : ℕ}

structure Families (P : A.Source G) (loc : ∀ v, L v →* G) (a₀ : ℕ) where
  center : ∀ v, L v →* GL n R
  depth : V → ℕ
  bound : ∀ v, depth v ≤ a₀
  kind : V → PlaceKind
  localFamily : ∀ v, Local.Family π (2*A.W-1) (depth v) ((kind v).rank (Fintype.card n ^ 2 - 1))
    (center v)
  mark : ∀ v x, P.seed.P (loc v x) = GeneralLinearGroup.map (principalAdicMk π A.N) (center v x)
  det : ∀ v x, GeneralLinearGroup.det (center v x) = δ (P.seed.d (loc v x))

namespace Families
variable (F : P.Families loc a₀) (hloc : ∀ v, Continuous (loc v))

abbrev lattice (v : V) := (F.localFamily v).lattice

def reader (v : V) (j : ℕ) (hj : j ≤ 2*A.W-1) :
    Reader (F.lattice v) j (P.LocalT loc hloc j v) where
  i := i
  adic := A.adic
  coord := LinearEquiv.refl R (TLayer n R π j)
  action := P.at_center (hj.trans A.size) (F.mark v)

/-- The embedding is used only in the width range. -/
def embed (j : ℕ) (v : V) :
    PowerLayer (V := (F.lattice v).Z) π j →ₗ[R] (P.LocalT loc hloc j v).cycles :=
  if h : j ≤ 2*A.W-1 then (F.reader hloc v j h).embed else 0

lemma embed_eq {j : ℕ} (hj : j ≤ 2*A.W-1) (v : V) :
    F.embed hloc j v = (F.reader hloc v j hj).embed := dif_pos hj

lemma value {j : ℕ} (hj : j ≤ 2*A.W-1) (v : V) (z : (F.lattice v).Z) (g : L v) :
    (F.embed hloc j v (layerProjection π j z)).val g =
      layerProjection π j (integralValue (F.lattice v) g z) := by
  rw [F.embed_eq hloc hj]
  rfl

lemma value_matrix {j : ℕ} (hj : j ≤ 2*A.W-1) (v : V) (z : (F.lattice v).Z) (g : L v) :
    (matrixEquiv π j i ((F.embed hloc j v (layerProjection π j z)).val g)).val =
      Local.modCochain π j z.val g := by
  erw [F.value hloc hj,matrix_mk]
  rfl

variable [Finite (ResidueField R)] (fin : ∀ j, Finite (P.T j).H1)

def lattices : (P.primal fin).Lattices loc hloc where
  base v := ModuleCat.of R (F.lattice v).Z
  embed := F.embed hloc
  injective j _ hj v := by
    erw [F.embed_eq hloc hj]
    exact (F.reader hloc v j hj).injective
  cobound j _ hj v := by
    erw [F.embed_eq hloc hj]
    exact (F.reader hloc v j hj).cobound
  include_eq := by
    intro j k _ jk hk v z
    obtain ⟨z,rfl⟩ := layerProjection_surjective (V := (F.lattice v).Z) π j z
    apply Subtype.ext
    funext g
    let B := A.adj.wide (integralTraceZeroCoordinateEquiv i) P.hq
    change (B.inclusion j k).map ((F.embed hloc j v (layerProjection π j z)).val g) =
      (F.embed hloc k v (layerProjection π k (π ^ (k-j) • z))).val g
    erw [B.inclusion_eq jk.le hk,F.value hloc (jk.le.trans hk),F.value hloc hk,incl_mk,map_smul]
  reduce_eq := by
    intro j k _ jk hk v z
    obtain ⟨z,rfl⟩ := layerProjection_surjective (V := (F.lattice v).Z) π k z
    apply Subtype.ext
    funext g
    let B := A.adj.wide (integralTraceZeroCoordinateEquiv i) P.hq
    change (B.reduction k j).map ((F.embed hloc k v (layerProjection π k z)).val g) =
      (F.embed hloc j v (layerProjection π j z)).val g
    erw [B.reduction_eq jk.le hk,F.value hloc hk,F.value hloc (jk.le.trans hk)]
    rfl

variable [Fintype V] (finY : ∀ j, Finite (P.Y j).H1)
  (tate : ∀ j v, Pairing R (P.LocalT loc hloc j v).H1 (P.LocalY loc hloc j v).H1 RationalCircle)

/-- The two Wiles identities and Tate transposition are stated
directly for the integral lattice reductions. -/
def global (signature : PlaceKind.signature F.kind)
    (adj : ∀ j k, 0 < j → j < k → k ≤ 2*A.W-1 → ∀ v x y,
      (tate k v).pair x (((P.twisted finY).incAt loc hloc j k v).h1 y) =
      (tate j v).pair (((P.primal fin).redAt loc hloc k j v).h1 x) y)
    (lo : (F.lattices hloc fin).CardinalFormula (P.twisted finY) tate (A.W-1))
    (hi : (F.lattices hloc fin).CardinalFormula (P.twisted finY) tate A.W) :
    P.Global loc hloc where
  finiteT := fin
  finiteY := finY
  Z := F.lattices hloc fin
  free v := (F.lattice v).free
  finite v := (F.lattice v).finite
  kind := F.kind
  signature := signature
  rank v := (F.lattice v).rank
  tate := tate
  adjoint := adj
  lower := lo
  upper := hi

#print axioms lattices
#print axioms global
end Families
end NewProof.Selmer.Triples.Setup.Source
