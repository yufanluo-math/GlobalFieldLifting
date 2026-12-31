module

public import NewProof.SelmerSetup
public import NewProof.WindowAlgebra

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# From the trace-zero quotient lattice to matrices over the quotient

The single omitted diagonal entry gives an isomorphism compatible
with reduction. It intertwines the action read on the joint quotient
with the action in the actual lifting window.
-/
noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing
set_option maxRecDepth 8000

section
variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]

def matrixEquiv (π : R) (j : ℕ) (i : n) :
    TLayer n R π j ≃ₗ[R] principalTraceZero n (Coeff π j) :=
  (latticeEquiv (integralTraceZeroCoordinateEquiv i) π j).trans
    ((integralTraceZeroCoordinateEquiv (R := Coeff π j) i).symm.restrictScalars R)

lemma matrix_mk (π : R) (j : ℕ) (i : n) (X : principalTraceZero n R) :
    matrixEquiv π j i (layerProjection π j X) = traceZeroMap (principalAdicMk π j) X := by
  apply (integralTraceZeroCoordinateEquiv i).injective
  change integralTraceZeroCoordinateEquiv i
    ((integralTraceZeroCoordinateEquiv i).symm (latticeEquiv (integralTraceZeroCoordinateEquiv i)
      π j (layerProjection π j X))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

lemma matrix_coord (π : R) (j : ℕ) (i : n) (X : TLayer n R π j) :
    integralTraceZeroCoordinateEquiv i (matrixEquiv π j i X) =
      latticeEquiv (integralTraceZeroCoordinateEquiv i) π j X :=
  (integralTraceZeroCoordinateEquiv i).apply_symm_apply _

lemma matrix_conjugates {S : Type} [CommRing S] (f : R →+* S) (U : GL n R)
    (X : principalTraceZero n R) :
    traceZeroMap f (traceZeroConjugation U X) =
      traceZeroConjugation (GeneralLinearGroup.map f U) (traceZeroMap f X) := by
  apply Subtype.ext
  change f.mapMatrix (U.val * X.val * U⁻¹.val) =
    f.mapMatrix U.val * f.mapMatrix X.val * (GeneralLinearGroup.map f U)⁻¹.val
  rw [map_mul,map_mul,← map_inv]
  rfl

end

namespace Triples.Setup.Source
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  (P : A.Source G) {j : ℕ}

omit [IsTopologicalRing R] [DiscreteTopology D] in
lemma matrix_at (hj : j ≤ A.N) (g : G) :
    matrixAt δ J π A.N A.L j (P.q g) = Window.red π hj (P.seed.P g) := by
  rw [matrixAt,dif_pos hj]
  rfl

theorem matrix_action (hj : j ≤ A.N) (g : G) (X : (P.T j).M) :
    matrixEquiv π j i ((P.T j).act g X) =
      traceZeroConjugation (Window.red π hj (P.seed.P g)) (matrixEquiv π j i X) := by
  apply (integralTraceZeroCoordinateEquiv i).injective
  erw [matrix_coord,← integralTraceZeroMatrixAction_mulVec,matrix_coord,← P.matrix_at hj g]
  exact vector_apply (latticeEquiv (integralTraceZeroCoordinateEquiv i) π j)
    (primalAt δ J π A.N A.L i j) (P.q g) X

variable {L : Type} [Group L] {σ : L →* GL n R} {loc : L →* G}

theorem at_center (hj : j ≤ A.N)
    (mark : ∀ x, P.seed.P (loc x) = GeneralLinearGroup.map (principalAdicMk π A.N) (σ x))
    (x : L) (X : principalTraceZero n R) :
    (P.T j).act (loc x) (layerProjection π j X) =
      layerProjection π j (traceZeroConjugation (σ x) X) := by
  apply (matrixEquiv π j i).injective
  erw [P.matrix_action hj,mark,matrix_mk,matrix_mk,matrix_conjugates]
  rfl

#print axioms matrix_action
#print axioms at_center
end Triples.Setup.Source
end NewProof.Selmer
