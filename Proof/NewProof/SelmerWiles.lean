module

public import NewProof.SelmerCards

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The Greenberg–Wiles balance

At archimedean places these expressions use ordinary invariants. The
only numerical statement from duality in this file is the product
identity on cardinalities of the two actual Selmer groups.
-/

noncomputable section
namespace NewProof.Selmer

/-- Local degree at a place over p, multiplicities of the two signs
at a real place, or one of the two remaining kinds of places. -/
inductive PlaceKind where
  | padic (degree : ℕ)
  | finiteAway
  | real (plus minus : ℕ)
  | complex

namespace PlaceKind

def degree : PlaceKind → ℕ
  | .padic n => n
  | _ => 0

def archDegree : PlaceKind → ℕ
  | .real _ _ => 1
  | .complex => 2
  | _ => 0

def rank (d : ℕ) : PlaceKind → ℕ
  | .padic n => d + n*d
  | .finiteAway => d
  | .real a b => 2*a*b
  | .complex => 0

def contribution (d : ℕ) : PlaceKind → ℕ
  | .real a b => 2*a*b
  | .complex => d
  | _ => 0

lemma rank_identity (v : PlaceKind) (d : ℕ) :
    (v.rank d : ℤ) - d = (v.degree : ℤ) * d - (v.archDegree : ℤ) * d +
      v.contribution d := by
  cases v <;> simp only [rank,degree,archDegree,contribution,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] <;> ring

variable {V : Type} [Fintype V] (kind : V → PlaceKind)

def signature : Prop := (∑ v, (kind v).degree) = ∑ v, (kind v).archDegree

def kappa (d : ℕ) : ℕ := ∑ v, (kind v).contribution d

lemma sum_ranks (sig : signature kind) (j d : ℕ) :
    (∑ v, ((j : ℤ) * (kind v).rank d - (j : ℤ) * d)) = (j : ℤ) * kappa kind d := by
  have h : (∑ v, ((kind v).degree : ℤ)) = ∑ v, ((kind v).archDegree : ℤ) := by
    rw [← Nat.cast_sum,← Nat.cast_sum]
    exact congrArg (Nat.cast : ℕ → ℤ) sig
  simp_rw [← mul_sub,rank_identity]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul,h,sub_self,zero_add,kappa,Nat.cast_sum]

end PlaceKind

namespace System.Lattices
open IsLocalRing
variable {R G V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {π : R} {W : ℕ} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {D : System G π W} {loc : ∀ v, L v →* G} {hloc : ∀ v, Continuous (loc v)}
  (A : D.Lattices loc hloc) (E : System G π W)
  {Q : Type} [AddCommGroup Q]
  (t : ∀ i v, Pairing R (D.atPlace loc hloc i v).H1 (E.atPlace loc hloc i v).H1 Q)
  [Fintype V]

/-- The product identity, with unramified terms outside S cancelled.
The symbols on the right use the actual Selmer submodules. -/
def CardinalFormula (j : ℕ) : Prop :=
  Nat.card (A.conditions.primal j) * Nat.card (E.coeff j).H0 *
    (∏ v, Nat.card (D.atPlace loc hloc j v).H0) =
  Nat.card (A.conditions.dual E t j) * Nat.card (D.coeff j).H0 *
    (∏ v, Nat.card (A.conditions.image j v))

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)]
  [∀ v, Module.Finite R (A.base v)] [∀ v, Module.Free R (A.base v)]

omit [Fintype V] [∀ v, Module.Free R (A.base v)] in
lemma finite_image (hπ : Irreducible π) (j : ℕ) (hj : 0 < j) (high : j ≤ 2*W-1) (v : V) :
    Finite (A.conditions.image j v) := by
  have : Finite (R ⧸ Ideal.span {π}) := by
    rw [← hπ.maximalIdeal_eq]
    exact inferInstanceAs (Finite (ResidueField R))
  have : Finite (LiftingAudit.SeedRootPowerLayers.PowerLayer (V := A.base v) π j) := finite_layer π j
  unfold LocalConditions.image
  rw [A.allowed j hj high v,← LinearMap.range_comp]
  exact finite_range _

theorem wiles (hπ : Irreducible π) (kind : V → PlaceKind) (sig : PlaceKind.signature kind)
    (d : ℕ) (ranks : ∀ v, Module.finrank R (A.base v) = (kind v).rank d)
    (adj : ∀ i k, 0 < i → i < k → k ≤ 2*W-1 → ∀ v x y,
      (t k v).pair x ((E.incAt loc hloc i k v).h1 y) =
        (t i v).pair ((D.redAt loc hloc k i v).h1 x) y)
    (j : ℕ) (hj : 0 < j) (high : j ≤ 2*W-1)
    (coeff : len R (D.coeff j).M = j*d) (card : A.CardinalFormula E t j) :
    Tower.Wiles A.conditions.primalTower (A.conditions.dualTower E t adj)
      (PlaceKind.kappa kind d) j := by
  have : Finite (R ⧸ Ideal.span {π}) := by
    rw [← hπ.maximalIdeal_eq]
    exact inferInstanceAs (Finite (ResidueField R))
  have : Finite (D.coeff j).M := D.finite j
  have : Finite (E.coeff j).M := E.finite j
  have : Finite (D.coeff j).H1 := D.finiteH1 j
  have : Finite (E.coeff j).H1 := E.finiteH1 j
  have : ∀ v, Finite (D.atPlace loc hloc j v).M := fun _ => D.finite j
  have : ∀ v, Finite (A.conditions.image j v) := A.finite_image hπ j hj high
  have term (v : V) :
      (len R (A.conditions.image j v) : ℤ) - len R (D.atPlace loc hloc j v).H0 =
        (j : ℤ) * (kind v).rank d - (j : ℤ) * d := by
    rw [A.local_term hπ j hj high v, ranks, coeff, Nat.cast_mul]
  have eq := wiles_card_to_length hπ.maximalIdeal_eq
    (ModuleCat.of R (A.conditions.primal j))
    (ModuleCat.of R (A.conditions.dual E t j))
    (ModuleCat.of R (D.coeff j).H0)
    (ModuleCat.of R (E.coeff j).H0)
    (fun v => ModuleCat.of R (A.conditions.image j v))
    (fun v => ModuleCat.of R (D.atPlace loc hloc j v).H0) card
  change (len R (A.conditions.primal j) : ℤ) - len R (A.conditions.dual E t j) =
    (len R (D.coeff j).H0 : ℤ) - len R (E.coeff j).H0 + (j : ℤ) * PlaceKind.kappa kind d
  rw [← PlaceKind.sum_ranks kind sig j d]
  conv_rhs =>
    arg 2
    enter [2,v]
    rw [← term v]
  exact eq

/-- The only cardinality equations used are the standard ones at
two adjacent levels. Neither cardinality formula has a last layer term. -/
theorem balance (hπ : Irreducible π) (kind : V → PlaceKind) (sig : PlaceKind.signature kind)
    (d : ℕ) (ranks : ∀ v, Module.finrank R (A.base v) = (kind v).rank d)
    (adj : ∀ i k, 0 < i → i < k → k ≤ 2*W-1 → ∀ v x y,
      (t k v).pair x ((E.incAt loc hloc i k v).h1 y) =
        (t i v).pair ((D.redAt loc hloc k i v).h1 x) y)
    (coeff : ∀ j, 0 < j → j ≤ 2*W-1 → len R (D.coeff j).M = j*d)
    (card₁ : A.CardinalFormula E t (W-1)) (card₂ : A.CardinalFormula E t W)
    (stable : len R (D.coeff W).H0 = len R (D.coeff (W-1)).H0)
    (stable' : len R (E.coeff W).H0 = len R (E.coeff (W-1)).H0) :
    len R (layer π (W-1) (A.conditions.primal W)) =
      len R (layer π (W-1) (A.conditions.dual E t W)) + PlaceKind.kappa kind d := by
  have width := D.width
  exact Tower.top_balance A.conditions.primalTower (A.conditions.dualTower E t adj)
    D.width _ stable stable'
    (A.wiles E t hπ kind sig d ranks adj _ (by omega) (by omega)
      (coeff _ (by omega) (by omega)) card₁)
    (A.wiles E t hπ kind sig d ranks adj _ (by omega) (by omega)
      (coeff _ (by omega) (by omega)) card₂)

#print axioms wiles
#print axioms balance
end System.Lattices
end NewProof.Selmer
