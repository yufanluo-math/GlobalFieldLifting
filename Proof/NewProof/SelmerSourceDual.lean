module

public import NewProof.SelmerFiniteDual
public import NewProof.SelmerSourceSystem

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Cartier duality on each finite marked source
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
variable [Finite (ResidueField R)] [CharP (ResidueField R) p]

omit [CharP (ResidueField R) p] in
lemma finite_trace (j : ℕ) : Finite (P.T j).M := by
  have := finite_coeff P.seed.irred j
  exact Finite.of_injective _ (latticeEquiv (integralTraceZeroCoordinateEquiv i) π j).injective

omit [CharP (ResidueField R) p] in
lemma finite_dual (j : ℕ) : Finite (P.Y j).M := by
  have := finite_coeff P.seed.irred j
  exact Finite.of_injective _ (latticeEquiv (dualEquiv i).symm π j).injective

omit [Finite (ResidueField R)] in
lemma torsion_trace (j : ℕ) (x : (P.T j).M) : p^j • x = 0 :=
  killed_by_residue_power P.seed.irred (layer_killed (V := principalTraceZero n R) π j) x

omit [Finite (ResidueField R)] in
lemma torsion_dual (j : ℕ) (y : (P.Y j).M) : p^j • y = 0 :=
  killed_by_residue_power P.seed.irred (layer_killed (V := DualLattice n R) π j) y

variable (χ : Primitive π (2*A.W-1))

def coefficient (hj : j ≤ 2*A.W-1) : FiniteDual (P.T j) (P.Y j) P.seed.u j where
  finiteT := P.finite_trace j
  finiteD := P.finite_dual j
  torsionT := P.torsion_trace j
  torsionD := P.torsion_dual j
  e := ⟨(χ.pairing (principalTraceZero n R) j).flip,fun r x y => χ.balanced r x y⟩
  perfect := by
    have := finite_coeff P.seed.irred j
    let b := (Pi.basisFun R (Diagonal.Idx i)).map (integralTraceZeroCoordinateEquiv i).symm
    exact χ.perfect b P.seed.irred.ne_zero hj
  twist := by
    intro g x y
    change χ.lower j (evaluation π j ((P.T j).act g x) ((P.Y j).act g y)) =
      cycloRep j (P.seed.u g) • χ.lower j (evaluation π j x y)
    rw [P.evaluation_action hj,cyclo_scalar P.seed.irred,map_nsmul]

lemma coefficient_apply (hj : j ≤ 2*A.W-1) (x : (P.T j).M) (y : (P.Y j).M) :
    (P.coefficient χ hj).e.pair x y = χ.lower j (evaluation π j x y) := rfl

#print axioms coefficient
end NewProof.Selmer.Triples.Setup.Source
