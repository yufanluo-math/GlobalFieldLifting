module

public import NewProof.SelmerSourceDual
public import NewProof.SelmerCupMap
public import NewProof.SelmerGlobal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Adjointness of the actual cohomology transition maps
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.Source
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing
set_option maxHeartbeats 350000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 50000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D] [IsTopologicalRing R] [DiscreteTopology D]
  {δ : D →* Rˣ} {π : R} {i c : n}
  {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G] (P : A.Source G) {j : ℕ}
variable [Finite (ResidueField R)] (ft : ∀ j, Finite (P.T j).H1)
  (fd : ∀ j, Finite (P.Y j).H1)
  {V : Type} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  (loc : ∀ v, L v →* G) (cont : ∀ v, Continuous (loc v)) {k : ℕ}

lemma included (v : V) (h : j ≤ k) (t : k ≤ 2*A.W-1) :
    ((P.twisted fd).incAt loc cont j k v).map = incl (V := DualLattice n R) π h :=
  Wide.inclusion_eq (A.car.wide (dualEquiv i).symm P.hq) h t

lemma reduced (v : V) (h : j ≤ k) (t : k ≤ 2*A.W-1) :
    ((P.primal ft).redAt loc cont k j v).map =
      layerReduction (V := principalTraceZero n R) π h :=
  Wide.reduction_eq (A.adj.wide (integralTraceZeroCoordinateEquiv i) P.hq) h t

variable (χ : Primitive π (2*A.W-1))

theorem adjoint_from_cup (v : V) (h : j ≤ k) (t : k ≤ 2*A.W-1)
    (low : Pairing R (P.LocalT loc cont j v).H1 (P.LocalY loc cont j v).H1 RationalCircle)
    (high : Pairing R (P.LocalT loc cont k v).H1 (P.LocalY loc cont k v).H1 RationalCircle)
    (inv : (L v → L v → RationalCircle) → RationalCircle)
    (cl : CupFormula (T := P.LocalT loc cont j v) (D := P.LocalY loc cont j v)
      (fun x y => χ.lower j (evaluation π j x y)) inv low)
    (ch : CupFormula (T := P.LocalT loc cont k v) (D := P.LocalY loc cont k v)
      (fun x y => χ.lower k (evaluation π k x y)) inv high)
    (x : (P.LocalT loc cont k v).H1) (y : (P.LocalY loc cont j v).H1) :
    high.pair x (((P.twisted fd).incAt loc cont j k v).h1 y) =
      low.pair (((P.primal ft).redAt loc cont k j v).h1 x) y := by
  refine CupFormula.adjoint ch cl ((P.primal ft).redAt loc cont k j v)
    ((P.twisted fd).incAt loc cont j k v) id ?_ (fun _ _ => rfl) x y
  intro x y
  rw [P.included fd loc cont v h t,P.reduced ft loc cont v h t]
  exact χ.transpose h t x y

#print axioms adjoint_from_cup
end NewProof.Selmer.Triples.Setup.Source
