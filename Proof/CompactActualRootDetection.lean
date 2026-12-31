module

public import ElementaryPrimitiveCoordinates
public import CompactSimultaneousAdicTests
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.RingTheory.Multiplicity

@[expose] public section


noncomputable section

namespace LiftingAudit.CompactActualRootDetection

open Set Topology Matrix
open ElementaryRootConjugation ElementaryDualRootDetection ElementaryDualMatrixWeights
open ElementaryRootSeedTests ElementaryRootJointTests ElementaryPrimitiveCoordinates
open scoped BigOperators

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R] [CharZero R]

local notation "Mat" => Matrix I I R
local notation "SL" => SpecialLinearGroup I R

variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]

omit [DecidableEq I] [IsDomain R] [CharZero R] [IsTopologicalRing R] [T2Space R] [CompactSpace R] in
private theorem primitiveCoordinates_closed (J : Ideal R) (hJ : IsOpen (J : Set R)) :
    IsClosed {X : Mat | primitiveCoordinates J X} := by
  have h : IsOpen (⋂ i : I, ⋂ j : I, (fun X : Mat => X i j) ⁻¹' (J : Set R)) :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hJ.preimage ((continuous_id : Continuous fun X : Mat => X).matrix_elem i j)
  convert h.isClosed_compl using 1
  ext X
  simp [primitiveCoordinates]

/-- The two actual lattices use compact matrix coordinates. The dual
weight at the pivot diagonal is zero in these coordinates. -/
def primitivePairs (J : Ideal R) (a : I) : Set (Mat × Mat) :=
  {p | p.1.trace = 0 ∧ p.2 a a = 0 ∧ primitiveCoordinates J p.1 ∧ primitiveCoordinates J p.2}

omit [DecidableEq I] [IsDomain R] [CharZero R] in
theorem isCompact_primitivePairs (J : Ideal R) (hJ : IsOpen (J : Set R)) (a : I) :
    IsCompact (primitivePairs J a) := by
  let : CompactSpace Mat := inferInstanceAs (CompactSpace (I → I → R))
  have htrace : IsClosed {p : Mat × Mat | p.1.trace = 0} :=
    isClosed_singleton.preimage continuous_fst.matrix_trace
  have hdiag : IsClosed {p : Mat × Mat | p.2 a a = 0} :=
    isClosed_singleton.preimage (continuous_snd.matrix_elem a a)
  have hprim := primitiveCoordinates_closed (I := I) J hJ
  exact (htrace.inter (hdiag.inter ((hprim.preimage continuous_fst).inter
    (hprim.preimage continuous_snd)))).isCompact

omit [DecidableEq I] [IsDomain R] [CharZero R] [T2Space R] [CompactSpace R] in
private theorem continuous_weight_left (X : Mat) : Continuous fun B : Mat => weightedMatrixEntries B X := by
  unfold weightedMatrixEntries
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_id : Continuous fun B : Mat => B).matrix_elem i j).mul continuous_const

/-- A single finite family of actual frames gives both adic tests on
all primitive primal elements and linear dual elements. -/
theorem finite_uniform_root_tests {a b : I} (hab : a ≠ b) (J : Ideal R) (hJ : IsAdic J) :
    ∃ (A : Finset SL) (m : ℕ), ∀ (X : traceZero I R) (ℓ : traceZero I R →ₗ[R] R),
      primitiveCoordinates J X.1 → primitiveCoordinates J (dualWeights a ℓ) →
      ∃ g ∈ A, (conjugateMatrix g (manuscriptPrimalSeed a b) * X.1).trace ∉ J ^ m ∧
        ℓ (conjugateRoot hab g) ∉ J ^ m := by
  let f (g : SL) (p : Mat × Mat) := (conjugateMatrix g (manuscriptPrimalSeed a b) * p.1).trace
  let d (g : SL) (p : Mat × Mat) := weightedMatrixEntries p.2 (conjugateMatrix g (single a b 1))
  have hJopen : IsOpen (J : Set R) := by simpa only [pow_one] using (isAdic_iff.mp hJ).1 1
  have hf (g : SL) : Continuous (f g) := (continuous_const.matrix_mul continuous_fst).matrix_trace
  have hd (g : SL) : Continuous (d g) := (continuous_weight_left _).comp continuous_snd
  have detector : ∀ p ∈ primitivePairs J a, ∃ g, f g p ≠ 0 ∧ d g p ≠ 0 := by
    rintro p ⟨htrace, hB, hXp, hBp⟩
    let X : traceZero I R := ⟨p.1, LinearMap.mem_ker.mpr htrace⟩
    let ℓ := weightFunctional p.2
    have hX : X ≠ 0 := by
      intro hz
      exact primitiveCoordinates_ne_zero hXp (congrArg Subtype.val hz)
    have hℓ : ℓ ≠ 0 := by
      intro hz
      apply primitiveCoordinates_ne_zero hBp
      rw [← dualWeights_weightFunctional a p.2 hB, show weightFunctional p.2 = 0 from hz]
      ext i j
      rfl
    obtain ⟨g, hg₀, hg₁⟩ := exists_joint_root_tests hab X hX ℓ hℓ
    refine ⟨g, hg₀, ?_⟩
    rw [weightFunctional_apply] at hg₁
    exact hg₁
  obtain ⟨A, m, hA⟩ := exists_finite_uniform_simultaneous_adic_tests J hJ
    (isCompact_primitivePairs J hJopen a) f d hf hd detector
  refine ⟨A, m, fun X ℓ hX hℓ => ?_⟩
  have hp : (X.1, dualWeights a ℓ) ∈ primitivePairs J a :=
    ⟨LinearMap.mem_ker.mp X.2, dualWeights_reference_zero a ℓ, hX, hℓ⟩
  obtain ⟨g, hg, h₁, h₂⟩ := hA (X.1, dualWeights a ℓ) hp
  change weightedMatrixEntries (dualWeights a ℓ) (conjugateRoot hab g).1 ∉ J ^ m at h₂
  rw [weighted_eq_dual] at h₂
  exact ⟨g, hg, h₁, h₂⟩

/-- Each primitive pair admits one frame in a common finite family
with both normalized uniformizer valuations bounded by the same
integer. In a discrete valuation ring `emultiplicity π` is this
normalized valuation, with value infinity at zero. -/
theorem finite_uniform_root_valuation_bound {a b : I} (hab : a ≠ b) {π : R} (hπ : π ≠ 0)
    (hAdic : IsAdic (Ideal.span {π} : Ideal R)) :
    ∃ (A : Finset SL) (B : ℕ), ∀ (X : traceZero I R) (ℓ : traceZero I R →ₗ[R] R),
      (¬ ∃ Y : traceZero I R, π • Y = X) →
      (¬ ∃ q : traceZero I R →ₗ[R] R, π • q = ℓ) →
      ∃ g ∈ A, emultiplicity π (conjugateMatrix g (manuscriptPrimalSeed a b) * X.1).trace ≤ B ∧
        emultiplicity π (ℓ (conjugateRoot hab g)) ≤ B := by
  obtain ⟨A, m, hA⟩ := finite_uniform_root_tests hab _ hAdic
  refine ⟨A, m, fun X ℓ hX hℓ => ?_⟩
  obtain ⟨g, hg, h₁, h₂⟩ := hA X ℓ ((primitive_traceZero_iff hπ X).2 hX)
    ((primitive_dual_iff π a ℓ).2 hℓ)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h₁ h₂
  exact ⟨g, hg, (emultiplicity_lt_iff_not_dvd.mpr h₁).le, (emultiplicity_lt_iff_not_dvd.mpr h₂).le⟩

#print axioms isCompact_primitivePairs
#print axioms finite_uniform_root_tests
#print axioms finite_uniform_root_valuation_bound

end LiftingAudit.CompactActualRootDetection
