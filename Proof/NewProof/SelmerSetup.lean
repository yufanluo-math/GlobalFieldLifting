module

public import NewProof.SelmerSimultaneous
public import NewProof.SelmerTarget
public import NewProof.SelmerWiles

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Data fixed before and during the enlargement of the support

The common matrix–determinant–cyclotomic image, constants, width and
norm target remain fixed. Only the quotient of the Galois group and
its local subgroups need vary.
-/

noncomputable section
namespace NewProof.Selmer.Triples
open Matrix LiftingAudit IsLocalRing IsDiscreteValuationRing

variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D]

structure Setup (δ : D →* Rˣ) (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))
    (π : R) (i c : n) where
  b : ℕ
  B : ℕ
  e : ℕ
  W : ℕ
  s : ℕ
  N : ℕ
  L : ℕ
  Q₀ : ℤ_[p]ˣ
  t : ℤ_[p] → SpecialLinearGroup n R
  adic : IsAdic (Ideal.span {π} : Ideal R)
  continuous : Continuous (algebraMap ℤ_[p] R)
  ram : addVal R (p : R) = e
  large : 2*(b+B+e)+1 < W
  size : 2*W-1 ≤ N
  cyclo : N+e ≤ L
  sep : s < L
  target : NormTarget J π W s e i c Q₀ t
  boundT : CompactBound (primal δ J i) π b
  boundD : CompactBound (dual δ J i) π b
  frames : FrameBound π target.distinct B

variable {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n}

namespace Setup
variable (A : Setup δ J π i c)

abbrev C := A.b+A.B+A.e

lemma length : 2*A.C < A.W := (Nat.lt_add_one _).trans A.large

lemma short : A.b < A.W := by have := A.large; omega

lemma long : 2*A.W-1 ≤ A.L := by have := A.size; have := A.cyclo; omega

variable [IsTopologicalRing R] [DiscreteTopology D]

abbrev adj := primalShared δ J i A.adic A.continuous A.target.width A.size A.L
abbrev car := dualShared δ J i A.adic A.continuous A.target.width A.size A.long

/-- The same approximation on a quotient G of the absolute Galois group. -/
structure Source (A : Setup δ J π i c) (G : Type) [Group G] [TopologicalSpace G] where
  seed : Seed G δ J π A.N
  lc : IsLocallyConstant (seed.P : G → GL n (Coeff π A.N))
  hd : Continuous seed.d
  hu : Continuous seed.u

namespace Source
variable {A} {G : Type} [Group G] [TopologicalSpace G] (P : A.Source G)

abbrev q := P.seed.left i A.L
lemma hq : IsLocallyConstant (P.q : G → _) :=
  P.seed.left_lc A.adic A.continuous P.lc P.hd P.hu i A.L

abbrev T (j : ℕ) := A.adj.adjoint P.hq j
abbrev Y (j : ℕ) := A.car.cartier P.hq j

theorem stable :
    len R (P.T A.W).H0 = len R (P.T (A.W-1)).H0 ∧
    len R (P.Y A.W).H0 = len R (P.Y (A.W-1)).H0 :=
  ⟨A.adj.stable (integralTraceZeroCoordinateEquiv i) A.boundT A.short P.hq (P.seed.left_onto i A.L),
   A.car.stable (dualEquiv i).symm A.boundD A.short P.hq (P.seed.left_onto i A.L)⟩

lemma t_killed (j : ℕ) (x : (P.T j).M) : π ^ j • x = 0 :=
  layer_killed (V := principalTraceZero n R) π j x

lemma y_killed (j : ℕ) (x : (P.Y j).M) : π ^ j • x = 0 :=
  layer_killed (V := DualLattice n R) π j x

@[instance_reducible] def topAction : Module (Coeff π A.W) (P.Y A.W).H1 :=
  coeffAction π A.W ((P.Y A.W).killed_h1 _ (P.y_killed A.W))

lemma topScalarTower :
    let _ := P.topAction
    IsScalarTower R (Coeff π A.W) (P.Y A.W).H1 :=
  coeffTower π A.W ((P.Y A.W).killed_h1 _ (P.y_killed A.W))

end Source
end Setup
#print axioms Setup.Source.stable
#print axioms Setup.Source.topScalarTower
end NewProof.Selmer.Triples
