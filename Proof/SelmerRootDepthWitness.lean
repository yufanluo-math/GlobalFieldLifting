module

public import CompactActualRootDetection
public import SeedRootPowerLayers
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section


noncomputable section

namespace LiftingAudit.SelmerRootDepthWitness

open Matrix SeedRootPowerLayers
open ElementaryRootConjugation ElementaryDualRootDetection ElementaryRootSeedTests
open ElementaryRootJointTests CompactActualRootDetection

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def scalarDepthIdeal (π : R) (n : ℕ) : Ideal R := Ideal.span {π ^ n}

abbrev ScalarDepth (π : R) (n : ℕ) := R ⧸ scalarDepthIdeal π n

/-- The actual reduction of a linear lattice evaluation at the
chosen precision. -/
def layerEvaluation (π : R) (n : ℕ) (ℓ : V →ₗ[R] R) :
    PowerLayer (V := V) π n →ₗ[R] ScalarDepth π n :=
  (powerLattice π n).liftQ ((Ideal.Quotient.mkₐ R (scalarDepthIdeal π n)).toLinearMap.comp ℓ) <| by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    change Ideal.Quotient.mk (scalarDepthIdeal π n) (ℓ (π ^ n • x)) = 0
    rw [map_smul, smul_eq_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨ℓ x, rfl⟩)

theorem layerEvaluation_apply_projection (π : R) (n : ℕ) (ℓ : V →ₗ[R] R) (x : V) :
    layerEvaluation π n ℓ (layerProjection π n x) =
      Ideal.Quotient.mk (scalarDepthIdeal π n) (ℓ x) := rfl

/-- Any value visible at depth `b+1` has a primitive leading
factor at some depth `a ≤ b`, over the same lattice. -/
theorem exists_primitive_leading_factor (π : R) (b : ℕ) (x : V)
    (hx : ¬ ∃ y : V, π ^ (b + 1) • y = x) :
    ∃ a ≤ b, ∃ X : V, x = π ^ a • X ∧ ¬ ∃ y : V, π • y = X := by
  induction b generalizing x with
  | zero =>
      refine ⟨0, le_rfl, x, by rw [pow_zero, one_smul], ?_⟩
      simpa only [Nat.zero_add, pow_one] using hx
  | succ b ih =>
      by_cases hx' : ∃ y : V, π • y = x
      · obtain ⟨y, rfl⟩ := hx'
        have hy : ¬ ∃ z : V, π ^ (b + 1) • z = y := by
          rintro ⟨z, rfl⟩
          exact hx ⟨z, by rw [pow_succ', mul_smul]⟩
        obtain ⟨a, ha, Z, hZ, hp⟩ := ih y hy
        exact ⟨a + 1, Nat.succ_le_succ ha, Z, by rw [hZ, pow_succ', mul_smul], hp⟩
      · exact ⟨0, Nat.zero_le _, x, by rw [pow_zero, one_smul], hx'⟩

variable [IsDomain R]

omit [AddCommGroup V] [Module R V] in
theorem smul_not_mem_scalarDepth (π : R) (hπ : π ≠ 0) {a b B : ℕ} (ha : a ≤ b)
    {z : R} (hz : z ∉ scalarDepthIdeal π (B + 1)) :
    π ^ a * z ∉ scalarDepthIdeal π (b + B + 1) := by
  intro h
  have hle : (scalarDepthIdeal π (b + B + 1) : Ideal R) ≤ scalarDepthIdeal π (a + (B + 1)) :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π (by omega))
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (hle h)
  rw [pow_add, mul_assoc] at hu
  exact hz (Ideal.mem_span_singleton.mpr ⟨u, mul_left_cancel₀ (pow_ne_zero a hπ) hu⟩)

section Matrices

variable {I D : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup D] [Module R D]

local notation "T" => traceZero I R
local notation "SL" => SpecialLinearGroup I R

/-- The exact primal trace evaluation in a designated frame. -/
def primalFrameEvaluation (a b : I) (g : SL) : T →ₗ[R] R :=
  (Matrix.traceLinearMap I R R).comp
    ((LinearMap.mulLeft R (conjugateMatrix g (manuscriptPrimalSeed a b))).comp
      (traceZero I R).subtype)

/-- The exact dual evaluation after choosing a generator of the
different and a coordinate on the rank-one twist. -/
def dualFrameEvaluation (Dcoords : D ≃ₗ[R] (T →ₗ[R] R)) {a b : I} (hab : a ≠ b)
    (g : SL) : D →ₗ[R] R where
  toFun L := Dcoords L (conjugateRoot hab g)
  map_add' L M := by rw [map_add, LinearMap.add_apply]
  map_smul' c L := by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply]

variable [CharZero R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]

/-- The same finite family of frames tests both actual lattices.
One frame bounds the two scalar evaluations of any pair visible at
depth `k+1`, by the common depth `k+B`. -/
theorem uniform_frame_depth_from_kernel_witnesses {a b : I} (hab : a ≠ b)
    {π : R} (hπ : π ≠ 0) (hAdic : IsAdic (Ideal.span {π} : Ideal R))
    (Dcoords : D ≃ₗ[R] (T →ₗ[R] R)) :
    ∃ (frames : Finset SL) (B : ℕ), ∀ (k : ℕ) (x : T) (l : D),
      (¬ ∃ y : T, π ^ (k + 1) • y = x) → (¬ ∃ y : D, π ^ (k + 1) • y = l) →
      ∃ g ∈ frames,
        primalFrameEvaluation a b g x ∉ scalarDepthIdeal π (k + B + 1) ∧
        dualFrameEvaluation Dcoords hab g l ∉ scalarDepthIdeal π (k + B + 1) := by
  obtain ⟨frames, B, hframes⟩ := finite_uniform_root_valuation_bound hab hπ hAdic
  refine ⟨frames, B, fun k x l hx hl => ?_⟩
  obtain ⟨i, hi, X, rfl, hX⟩ := exists_primitive_leading_factor π k x hx
  obtain ⟨j, hj, L, rfl, hL⟩ := exists_primitive_leading_factor π k l hl
  have hdual : ¬ ∃ M : T →ₗ[R] R, π • M = Dcoords L := by
    rintro ⟨M, hM⟩
    refine hL ⟨Dcoords.symm M, Dcoords.injective ?_⟩
    rw [map_smul, LinearEquiv.apply_symm_apply, hM]
  obtain ⟨g, hg, hprimal, hdualVal⟩ := hframes X (Dcoords L) hX hdual
  have hB : (B : ℕ∞) < ↑(B + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self B
  have hz : primalFrameEvaluation a b g X ∉ scalarDepthIdeal π (B + 1) :=
    fun h => (emultiplicity_lt_iff_not_dvd.mp (hprimal.trans_lt hB)) (Ideal.mem_span_singleton.mp h)
  have ht : dualFrameEvaluation Dcoords hab g L ∉ scalarDepthIdeal π (B + 1) :=
    fun h => (emultiplicity_lt_iff_not_dvd.mp (hdualVal.trans_lt hB)) (Ideal.mem_span_singleton.mp h)
  refine ⟨g, hg, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul]
    exact smul_not_mem_scalarDepth π hπ hi hz
  · rw [map_smul, smul_eq_mul]
    exact smul_not_mem_scalarDepth π hπ hj ht

end Matrices

#print axioms layerEvaluation_apply_projection
#print axioms exists_primitive_leading_factor
#print axioms uniform_frame_depth_from_kernel_witnesses

end LiftingAudit.SelmerRootDepthWitness
