module

public import NewProof.SelmerSetup
public import NewProof.SelmerEvaluation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Equivariance for the cyclotomic twist

A single integral triple above a Galois element computes both
actions. The two conjugations cancel before reducing coefficients.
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

omit [IsTopologicalRing R] [DiscreteTopology D] in
lemma triple (g : G) :
    ∃ a : ↥(group δ J), P.q g = right δ J π A.N A.L a ∧ cyc δ J a = P.seed.u g := by
  obtain ⟨a,h₁,h₂⟩ := P.seed.lifts i g
  refine ⟨a,Subtype.ext (Prod.ext h₁.symm ?_),congrArg Prod.snd h₂⟩
  change (P.seed.d g,readUnit p π A.L (P.seed.u g)) =
    (a.val.2.1,readUnit p π A.L a.val.2.2)
  rw [h₂]

lemma adjoint_triple (hj : j ≤ 2*A.W-1) {g : G} {a : ↥(group δ J)}
    (e : P.q g = right δ J π A.N A.L a) (x : principalTraceZero n R) :
    (P.T j).act g (layerProjection π j x) =
      layerProjection π j (traceZeroConjugation (mat δ J a) x) := by
  let E := integralTraceZeroCoordinateEquiv (R := R) i
  change vectorAction (latticeEquiv E π j) (A.adj.matrix j) (P.q g) _ = _
  rw [e,matrix_layer E _ _ (primal δ J i a) (A.adj.read j hj a)]
  change layerProjection π j (E.symm ((integralTraceZeroMatrixAction i (mat δ J a)).val *ᵥ E x)) = _
  rw [integralTraceZeroMatrixAction_mulVec,E.symm_apply_apply]

lemma cartier_triple (hj : j ≤ 2*A.W-1) {g : G} {a : ↥(group δ J)}
    (e : P.q g = right δ J π A.N A.L a) (y : DualLattice n R) :
    (P.Y j).act g (layerProjection π j y) =
      layerProjection π j (dualEquiv i ((dual δ J i a).val *ᵥ (dualEquiv i).symm y)) := by
  let E := (dualEquiv (R := R) i).symm
  change vectorAction (latticeEquiv E π j) (A.car.matrix j) (P.q g) _ = _
  rw [e,matrix_layer E _ _ (dual δ J i a) (A.car.read j hj a)]
  rfl

theorem evaluation_action (hj : j ≤ 2*A.W-1) (g : G) (x : (P.T j).M) (y : (P.Y j).M) :
    evaluation π j ((P.T j).act g x) ((P.Y j).act g y) =
      algebraMap ℤ_[p] R (P.seed.u g).val • evaluation π j x y := by
  obtain ⟨a,e,u⟩ := P.triple g
  obtain ⟨x,rfl⟩ := layerProjection_surjective (V := principalTraceZero n R) π j x
  obtain ⟨y,rfl⟩ := layerProjection_surjective (V := DualLattice n R) π j y
  rw [P.adjoint_triple hj e,P.cartier_triple hj e,evaluation_mk,evaluation_mk,dual_apply,
    (dualEquiv i).apply_symm_apply,u]
  have hinv : traceZeroConjugation (mat δ J a)⁻¹ (traceZeroConjugation (mat δ J a) x) = x :=
    (traceZeroConjugation (mat δ J a)).symm_apply_apply x
  rw [hinv,map_mul]
  rfl

#print axioms evaluation_action
end NewProof.Selmer.Triples.Setup.Source
