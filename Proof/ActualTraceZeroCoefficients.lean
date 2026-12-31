module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Mathlib.Tactic

@[expose] public section


/-! Actual trace-zero integral matrix lattice and all its uniformizer
quotients, including when the residue characteristic divides the rank. -/

noncomputable section

namespace ActualTraceZeroCoefficients

variable (R S I : Type*) [CommRing R] [CommRing S] [Algebra R S] [Fintype I] [DecidableEq I]

abbrev TraceZero := LinearMap.ker (Matrix.traceLinearMap I R S)

omit [DecidableEq I] in
@[simp] theorem trace_of_mem (X : TraceZero R S I) :
    Matrix.trace (X : Matrix I I S) = 0 := X.property

omit [DecidableEq I] in
theorem trace_map (X : Matrix I I R) :
    Matrix.trace (X.map (algebraMap R S)) = algebraMap R S (Matrix.trace X) := by
  simp [Matrix.trace, Matrix.diag_apply, map_sum]

def coefficientReduce : TraceZero R R I →ₗ[R] TraceZero R S I :=
  ((Algebra.linearMap R S).mapMatrix.comp (TraceZero R R I).subtype).codRestrict _
    (fun x => LinearMap.mem_ker.mpr (by
      change Matrix.trace ((x : Matrix I I R).map (algebraMap R S)) = 0
      rw [trace_map, trace_of_mem, map_zero]))

omit [DecidableEq I] in
@[simp] theorem coefficientReduce_val (x : TraceZero R R I) :
    (coefficientReduce R S I x : Matrix I I S) = (x : Matrix I I R).map (algebraMap R S) := rfl

def traceOne (i : I) : Matrix I I R :=
  Matrix.diagonal (fun j => if j = i then 1 else 0)

@[simp] theorem trace_traceOne (i : I) : Matrix.trace (traceOne R I i) = 1 := by
  rw [traceOne, Matrix.trace_diagonal, Finset.sum_ite_eq']
  simp

/-- Lift each entry, then correct a single diagonal entry. No division
by the matrix size is needed. -/
theorem coefficientReduce_surjective (i : I)
    (surj : Function.Surjective (algebraMap R S)) :
    Function.Surjective (coefficientReduce R S I) := by
  intro X
  let Y : Matrix I I R := fun i j => (surj ((X : Matrix I I S) i j)).choose
  have lift : Y.map (algebraMap R S) = X.val := by
    ext i j
    exact (surj ((X : Matrix I I S) i j)).choose_spec
  have zero : algebraMap R S (Matrix.trace Y) = 0 := by
    rw [← trace_map R S I Y, lift, trace_of_mem]
  let corrected := Y - Matrix.trace Y • traceOne R I i
  have traceCorrect : Matrix.trace corrected = 0 := by
    simp [corrected, Matrix.trace_sub, smul_eq_mul]
  refine ⟨⟨corrected, traceCorrect⟩, ?_⟩
  apply Subtype.ext
  rw [coefficientReduce_val]
  ext j l
  change algebraMap R S (Y j l - Matrix.trace Y * traceOne R I i j l) = X.val j l
  rw [map_sub, map_mul, zero, zero_mul, sub_zero]
  exact congrArg (fun M : Matrix I I S => M j l) lift

section Uniformizer

variable [IsDomain R]
variable (π : R) (r : ℕ)

abbrev PowerIdeal := Ideal.span ({π^r} : Set R)
abbrev RingAt := R ⧸ PowerIdeal R π r

def reduceMatrixPower : TraceZero R R I →ₗ[R] TraceZero R (RingAt R π r) I :=
  coefficientReduce R (RingAt R π r) I

def scalePower : TraceZero R R I →ₗ[R] TraceZero R R I :=
  π^r • LinearMap.id

omit [DecidableEq I] in
/-- The actual kernel of reduction is the image of multiplication by
the power of the uniformizer on the trace-zero lattice itself. -/
theorem reduction_kernel (nonzero : π ≠ 0) :
    LinearMap.ker (reduceMatrixPower R I π r) = LinearMap.range (scalePower R I π r) := by
  ext x
  constructor
  · intro h
    have hx := LinearMap.mem_ker.mp h
    have individual (i j : I) : π^r ∣ (x : Matrix I I R) i j := by
      have entry := congrArg (fun y : TraceZero R (RingAt R π r) I =>
        (y : Matrix I I (RingAt R π r)) i j) hx
      change Ideal.Quotient.mk (PowerIdeal R π r) ((x : Matrix I I R) i j) = 0 at entry
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp entry)
    let T : Matrix I I R := fun i j => (individual i j).choose
    have matched : (x : Matrix I I R) = π^r • T := by
      ext i j
      exact (individual i j).choose_spec
    have htrace : Matrix.trace T = 0 := by
      have zero := trace_of_mem R R I x
      rw [matched, Matrix.trace_smul, smul_eq_mul] at zero
      exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ nonzero)
    refine ⟨⟨T, htrace⟩, ?_⟩
    apply Subtype.ext
    exact matched.symm
  · rintro ⟨T, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    ext i j
    change Ideal.Quotient.mk (PowerIdeal R π r) (π^r * (T : Matrix I I R) i j) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

/-- The quotient of the actual lattice, rather than a model of the
same rank, is the trace-zero matrix module over the actual ring quotient. -/
def traceZeroPowerEquiv (i : I) (nonzero : π ≠ 0) :
    (TraceZero R R I ⧸ LinearMap.range (scalePower R I π r)) ≃ₗ[R]
      TraceZero R (RingAt R π r) I :=
  (Submodule.quotEquivOfEq _ _ (reduction_kernel R I π r nonzero).symm).trans
    ((reduceMatrixPower R I π r).quotKerEquivOfSurjective
      (coefficientReduce_surjective R (RingAt R π r) I i Ideal.Quotient.mk_surjective))

end Uniformizer

section FiniteResidue

variable [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]

theorem finite_ringAt (π : R) (uniformizer : Irreducible π) (r : ℕ) :
    Finite (RingAt R π r) := by
  have generated : (Ideal.span ({π} : Set R)).FG := Submodule.fg_span (Set.finite_singleton π)
  haveI : Finite (R ⧸ Ideal.span ({π} : Set R)) := by
    rw [← uniformizer.maximalIdeal_eq]
    exact (inferInstance : Finite (IsLocalRing.ResidueField R))
  simpa only [Ideal.span_singleton_pow] using Ideal.finite_quotient_pow generated r

omit [DecidableEq I] in
theorem finite_traceZeroAt (π : R) (uniformizer : Irreducible π) (r : ℕ) :
    Finite (TraceZero R (RingAt R π r) I) := by
  haveI := finite_ringAt R π uniformizer r
  exact Finite.of_injective _ Subtype.val_injective

end FiniteResidue

#print axioms coefficientReduce_surjective
#print axioms reduction_kernel
#print axioms traceZeroPowerEquiv
#print axioms finite_ringAt
#print axioms finite_traceZeroAt

end ActualTraceZeroCoefficients
