module

public import NewProof.SelmerFiniteDual
public import NewProof.SelmerCup
public import NewProof.SelmerActual
public import NewProof.SelmerCycleBridge

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Arithmetic theorems at a single finite level

These inputs quantify over finite pairs of modules in Cartier
duality and arbitrary local submodules. The cone statement uses
all local cocycles. There are no integral families or restrictions
relating two levels or changing the set of primes.
-/
noncomputable section
namespace NewProof.Selmer.Standard
open Matrix LiftingAudit NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 8000
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 55000
variable {R G V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v))
  (T D : Action R G)

abbrev atLocal (v : V) := T.restrict (loc v) (hloc v)
abbrev res (v : V) := T.res (loc v) (hloc v)

abbrev LocalPairings :=
  ∀ v, Pairing R (atLocal loc hloc T v).H1 (atLocal loc hloc D v).H1 RationalCircle

variable [Fintype V]

def OrderFormula (t : LocalPairings loc hloc T D) : Prop :=
  ∀ Z : ∀ v, Submodule R (atLocal loc hloc T v).H1,
    Nat.card (selmer (P := fun v => (atLocal loc hloc T v).H1) (res loc hloc T) Z) * Nat.card D.H0 *
      (∏ v, Nat.card (atLocal loc hloc T v).H0) =
    Nat.card (selmer (P := fun v => (atLocal loc hloc D v).H1) (res loc hloc D) (fun v => perp (t v) (Z v))) *
      Nat.card T.H0 * (∏ v, Nat.card (Z v))

variable [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]
  {n : Type} [Fintype n] [DecidableEq n] {π : R} {j : ℕ}
  (Q : G →* GL n (Coeff π j)) (hQ : IsLocallyConstant Q)

def cone : Family π n G L j := ⟨loc,hloc,Q,hQ⟩

def bridge (e : T.M ≃ₗ[R] principalTraceZero n (Coeff π j))
    (he : ∀ g x, e (T.act g x) = adjoint Q g (e x)) (v : V) :
    CycleBridge (cone loc hloc Q hQ) v (atLocal loc hloc T v) :=
  ⟨e,fun g => he (loc v g)⟩

abbrev allCycles : Conditions (cone loc hloc Q hQ) := fun _ => ⊤

/-- The sign of the transpose is irrelevant to these equalities
of zero tests. The domain contains every tuple of local cocycles. -/
structure CompactLaw (t : LocalPairings loc hloc T D)
    (e : T.M ≃ₗ[R] principalTraceZero n (Coeff π j))
    (he : ∀ g x, e (T.act g x) = adjoint Q g (e x)) where
  pair : (cone loc hloc Q hQ).H2c →+ D.H1 →+ RationalCircle
  balanced : ∀ (r : R) x y, pair (principalAdicMk π j r • x) y = pair x (r • y)
  perfect : Function.Surjective pair.flip
  transpose : ∀ z y,
    pair (localBoundary (cone loc hloc Q hQ) (allCycles loc hloc Q hQ) z) y = 0 ↔
    ∑ v, (t v).pair ((atLocal loc hloc T v).cl
      ((bridge loc hloc T Q hQ e he v).cycles.symm (z v).val)) (res loc hloc D v y) = 0

structure Tate (π : R) (j : ℕ) (e : Pairing R T.M D.M RationalCircle)
    (inv : ∀ v, (L v → L v → RationalCircle) → RationalCircle) where
  t : LocalPairings loc hloc T D
  cup : ∀ v, CupFormula (T := atLocal loc hloc T v) (D := atLocal loc hloc D v)
    (fun x y => e.pair x y) (inv v) (t v)
  perfect : ∀ v, Function.Injective (t v).pair.flip
  orders : OrderFormula loc hloc T D t
  compact : ∀ (n : Type) [Fintype n] [DecidableEq n] (Q : G →* GL n (Coeff π j))
    (hQ : IsLocallyConstant Q) (E : T.M ≃ₗ[R] principalTraceZero n (Coeff π j))
    (hE : ∀ g x, E (T.act g x) = adjoint Q g (E x)),
    CompactLaw loc hloc T D Q hQ t E hE

#print axioms OrderFormula
#print axioms CompactLaw
#print axioms Tate
end NewProof.Selmer.Standard
