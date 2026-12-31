module

public import TraceZeroAlternatingUniqueness433
public import TraceZeroOneLayerAlternating433
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section


/-! Equivariance of a trace-zero alternating form forces its unique
bracket functional to be fixed under the actual twisted conjugation. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "B[" X "," Y "]" => (X * Y - Y * X)

def traceZeroMatrixConj433 (s : GL I k) (X : Mat) : Mat := s.val * X * s⁻¹.val

theorem traceZeroMatrixConj_mul433 (s : GL I k) (X Y : Mat) :
    traceZeroMatrixConj433 s X * traceZeroMatrixConj433 s Y = traceZeroMatrixConj433 s (X * Y) := by
  unfold traceZeroMatrixConj433
  calc
    s.val * X * s⁻¹.val * (s.val * Y * s⁻¹.val) =
        s.val * X * (s⁻¹.val * s.val) * Y * s⁻¹.val := by simp only [Matrix.mul_assoc]
    _ = s.val * (X * Y) * s⁻¹.val := by
      rw [show s⁻¹.val * s.val = 1 from s.inv_val, mul_one, Matrix.mul_assoc s.val X Y]

theorem traceZeroMatrixConj_sub433 (s : GL I k) (X Y : Mat) :
    traceZeroMatrixConj433 s (X - Y) = traceZeroMatrixConj433 s X - traceZeroMatrixConj433 s Y := by
  unfold traceZeroMatrixConj433
  rw [Matrix.mul_sub, Matrix.sub_mul]

theorem traceZeroMatrixConj_trace433 (s : GL I k) (X : Mat) :
    (traceZeroMatrixConj433 s X).trace = X.trace := by
  unfold traceZeroMatrixConj433
  rw [Matrix.trace_mul_cycle s.val X s⁻¹.val, show s⁻¹.val * s.val = 1 from s.inv_val, one_mul]

def traceZeroAdjoint433 (s : GL I k) (X : sl) : sl :=
  ⟨traceZeroMatrixConj433 s X.1, by
    change (traceZeroMatrixConj433 s X.1).trace = 0
    rw [traceZeroMatrixConj_trace433]
    exact X.2⟩

theorem traceZeroMatrixConj_trace_pair433 (s : GL I k) (X A : Mat) :
    (traceZeroMatrixConj433 s X * A).trace = (X * traceZeroMatrixConj433 s⁻¹ A).trace := by
  unfold traceZeroMatrixConj433
  rw [inv_inv]
  calc
    (s.val * X * s⁻¹.val * A).trace = (s.val * (X * (s⁻¹.val * A))).trace := by
      simp only [Matrix.mul_assoc]
    _ = (X * (s⁻¹.val * A * s.val)).trace := by
      rw [Matrix.trace_mul_comm s.val, Matrix.mul_assoc X]
 
variable [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "Tr" => Algebra.trace P k

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra

omit [Fintype k] in
theorem traceZeroBracketAndTrace_conj433 (s : GL I k) (A : Mat) (c : k) (X Y : sl) :
    traceZeroBracketAndTrace433 p A c (traceZeroAdjoint433 s X) (traceZeroAdjoint433 s Y) =
      traceZeroBracketAndTrace433 p (traceZeroMatrixConj433 s⁻¹ A) c X Y := by
  unfold traceZeroBracketAndTrace433
  change Tr ((B[traceZeroMatrixConj433 s X.1, traceZeroMatrixConj433 s Y.1] * A).trace) +
      Tr (c * (traceZeroMatrixConj433 s X.1 * traceZeroMatrixConj433 s Y.1).trace) = _
  rw [traceZeroMatrixConj_mul433, traceZeroMatrixConj_mul433, ← traceZeroMatrixConj_sub433,
    traceZeroMatrixConj_trace_pair433, traceZeroMatrixConj_trace433]

omit [Fintype k] [DecidableEq I] in
theorem traceZeroBracketAndTrace_scale433 (u : P) (A : Mat) (c : k) (X Y : sl) :
    traceZeroBracketAndTrace433 p ((algebraMap P k u) • A) (algebraMap P k u * c) X Y =
      u * traceZeroBracketAndTrace433 p A c X Y := by
  have hTr (z : k) : Tr (algebraMap P k u * z) = u * Tr z := by
    rw [← Algebra.smul_def]
    exact map_smul Tr u z
  unfold traceZeroBracketAndTrace433
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc, hTr, hTr, mul_add]

theorem traceZeroBracketAndTrace_twistedInvariant433 {G : Type*} [Group G]
    (i₀ : I) (hrank : 3 ≤ Fintype.card I ∨ (2 : k) ≠ 0)
    (ρ : G →* GL I k) (χ : G →* Pˣ) (A : Mat) (c : k) (hc : p = 2 ∨ c = 0)
    (h : ∀ g X Y, traceZeroBracketAndTrace433 p A c (traceZeroAdjoint433 (ρ g) X)
      (traceZeroAdjoint433 (ρ g) Y) = (χ g).val * traceZeroBracketAndTrace433 p A c X Y) :
    ∀ g, q ((algebraMap P k (χ g).val) • traceZeroMatrixConj433 (ρ g) A) = q A := by
  intro g
  have hScalar : ∀ t : G, algebraMap P k (χ t).val * c = c := by
    intro t
    rcases hc with hp | hc
    · subst p
      have hunit : χ t = 1 := Subsingleton.elim _ _
      rw [hunit, Units.val_one, map_one, one_mul]
    · rw [hc, mul_zero]
  have hAllowed : (2 : k) = 0 ∨ c = 0 := hc.imp (traceZeroTwo_eq_zero_of_prime_two433 p) id
  have heq (X Y : sl) :
      traceZeroBracketAndTrace433 p (traceZeroMatrixConj433 (ρ g) A) c X Y =
        traceZeroBracketAndTrace433 p (algebraMap P k (χ g⁻¹).val • A) c X Y := by
    have hg := h g⁻¹ X Y
    rw [traceZeroBracketAndTrace_conj433, map_inv, inv_inv,
      ← traceZeroBracketAndTrace_scale433, hScalar] at hg
    exact hg
  have hq := (traceZeroBracketAndTrace_unique433 p i₀ hrank _
    _ c c hAllowed hAllowed heq).2
  rw [map_smul, hq, map_smul, smul_smul, ← map_mul, map_inv,
    show (χ g).val * (χ g)⁻¹.val = 1 from (χ g).val_inv, map_one, one_smul]

#print axioms traceZeroBracketAndTrace_conj433
#print axioms traceZeroBracketAndTrace_scale433
#print axioms traceZeroBracketAndTrace_twistedInvariant433

end LiftingAudit
