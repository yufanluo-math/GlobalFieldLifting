module

public import NewProof.SelmerPrime
public import SelmerRootDepthWitness

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Lemma 10.3 and simultaneous visibility in finite coefficients

The integral root detection proof is the earlier source
`CompactActualRootDetection`. Its proof uses elementary matrix words
and compactness. We use its actual integral evaluations to construct
the two finite linear maps appearing in the prime argument.
-/

noncomputable section
namespace NewProof.Selmer

open Matrix LiftingAudit
open ElementaryRootJointTests ElementaryDualRootDetection ElementaryRootConjugation ElementaryRootSeedTests
open CompactActualRootDetection SelmerRootDepthWitness SeedRootPowerLayers

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- Evaluation on the actual lattice quotient, with the ideal-power
presentation of the scalar ring used by the drop calculation. -/
def scalarEval (π : R) (W : ℕ) (ℓ : V →ₗ[R] R) :
    PowerLayer (V := V) π W →ₗ[R] Coeff π W :=
  (powerLattice π W).liftQ (((Ideal.span {π} : Ideal R)^W).mkQ.comp ℓ) (by
    rintro _ ⟨x, rfl⟩
    change Ideal.Quotient.mk _ (ℓ (π ^ W • x)) = 0
    rw [map_smul, smul_eq_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact dvd_mul_right _ _)

lemma scalarEval_projection (π : R) (W : ℕ) (ℓ : V →ₗ[R] R) (x : V) :
    scalarEval π W ℓ (layerProjection π W x) =
    Ideal.Quotient.mk ((Ideal.span {π} : Ideal R)^W) (ℓ x) := rfl

variable {I D : Type} [Fintype I] [DecidableEq I] [AddCommGroup D] [Module R D]
    [IsDomain R] [CharZero R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]
    {π : R} {a c : I}

/-- The rank-two convention is encoded by the literal branch on the
cardinality of I. One frame works for both primitive witnesses. -/
theorem lemma_10_3 (hac : a ≠ c) (hπ : π ≠ 0) (hAdic : IsAdic (Ideal.span {π} : Ideal R)) :
    ∃ (frames : Finset (SpecialLinearGroup I R)) (B : ℕ),
      ∀ (x : traceZero I R) (ℓ : traceZero I R →ₗ[R] R),
      (¬ ∃ y : traceZero I R, π • y = x) →
      (¬ ∃ q : traceZero I R →ₗ[R] R, π • q = ℓ) →
      ∃ g ∈ frames,
        emultiplicity π (conjugateMatrix g (if Fintype.card I = 2 then single a a 1
          else single a a 1 - single c c 1) * x.val).trace ≤ B ∧
        emultiplicity π (ℓ (conjugateRoot hac g)) ≤ B :=
  finite_uniform_root_valuation_bound hac hπ hAdic

/-- B is chosen before b and W. This is the frame hypothesis of
`prime_ideals`, proved on the two actual lattice quotients. -/
theorem quotient_frames (hac : a ≠ c) (hπ : π ≠ 0) (hAdic : IsAdic (Ideal.span {π} : Ideal R))
    (coords : D ≃ₗ[R] (traceZero I R →ₗ[R] R)) :
    ∃ (frames : Finset (SpecialLinearGroup I R)) (B : ℕ), ∀ (b W : ℕ) (high : b+B+1 ≤ W),
      ∀ (x : PowerLayer (V := traceZero I R) π W) (y : PowerLayer (V := D) π W),
      layerReduction π (show b+1 ≤ W by omega) x ≠ 0 →
      layerReduction π (show b+1 ≤ W by omega) y ≠ 0 →
      ∃ g ∈ frames,
        trunc π high (scalarEval π W (primalFrameEvaluation a c g) x) ≠ 0 ∧
        trunc π high (scalarEval π W (dualFrameEvaluation coords hac g) y) ≠ 0 := by
  obtain ⟨frames,B,test⟩ := uniform_frame_depth_from_kernel_witnesses hac hπ hAdic coords
  refine ⟨frames,B,?_⟩
  intro b W high x y hx hy
  obtain ⟨X,rfl⟩ := layerProjection_surjective π W x
  obtain ⟨Y,rfl⟩ := layerProjection_surjective π W y
  rw [layerReduction_apply_projection, ne_eq, layerProjection_eq_zero_iff] at hx hy
  obtain ⟨g,hg,ht,hd⟩ := test b X Y hx hy
  refine ⟨g,hg,?_,?_⟩
  · rw [scalarEval_projection, ne_eq, trunc_mk_zero_iff]
    exact fun h => ht (Ideal.mem_span_singleton.mpr h)
  · rw [scalarEval_projection, ne_eq, trunc_mk_zero_iff]
    exact fun h => hd (Ideal.mem_span_singleton.mpr h)

#print axioms lemma_10_3
#print axioms quotient_frames
end NewProof.Selmer
