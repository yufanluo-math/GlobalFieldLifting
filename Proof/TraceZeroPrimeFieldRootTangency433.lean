module

public import TraceZeroRootTangency433
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod

@[expose] public section


/-! Proposition 4.1 with the actual prime field of the finite field.
The odd and dyadic branches retain the manuscript's size and rank bounds. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k : Type*} [Field k] [Fintype k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra

local notation "Fp" => ZMod p
local notation "Mat" n:max => Matrix (Fin n) (Fin n) k
local notation "TrZ" n:max => LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)
local notation "ScQ" n:max => Mat n ⧸ traceZeroScalarLine k (Fin n)

theorem traceZeroPrimeFieldRootTangency433 (n : ℕ)
    (h : (Odd p ∧ 2 ≤ n ∧ 5 ≤ Fintype.card k) ∨
      (p = 2 ∧ 3 ≤ n ∧ 8 ≤ Fintype.card k))
    (T : RestrictScalars Fp k (TrZ n) →ₗ[Fp] RestrictScalars Fp k (ScQ n)) :
    let toTrace := RestrictScalars.addEquiv Fp k (TrZ n)
    let toQuot := RestrictScalars.addEquiv Fp k (ScQ n)
    let project := Submodule.mkQ (traceZeroScalarLine k (Fin n))
    (∀ X, (toTrace X : Mat n) ∈ traceZeroMatrixRoots (Fin n) k →
      toQuot (T X) ∈ (traceZeroScalarQuotientBracket (toTrace X : Mat n)).range) ↔
      ∃ A : Mat n, ∃ scalar : k, ∀ X,
        toQuot (T X) = project ((toTrace X : Mat n) * A - A * (toTrace X : Mat n) +
          scalar • (toTrace X : Mat n)) := by
  refine traceZeroRootTangency433 (F := Fp) (k := k) n ?_ T
  have hp : p.Prime := Fact.out
  rcases h with ⟨hOdd, hn, hk⟩ | ⟨hp₂, hn, hk⟩
  · have hpne : p ≠ 2 := by
      obtain ⟨d, hd⟩ := hOdd
      omega
    have h₂ : (2 : k) ≠ 0 := by
      intro hzero
      have hcast : ((2 : ℕ) : k) = 0 := by simpa only [Nat.cast_two] using hzero
      have hdvd := (CharP.cast_eq_zero_iff k p 2).mp hcast
      exact hpne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    have hF : 3 ≤ Fintype.card Fp := by
      rw [ZMod.card]
      have hmin := hp.two_le
      omega
    exact Or.inl ⟨h₂, hF, hk, hn⟩
  · have hdvd : p ∣ (2 : ℕ) := by rw [hp₂]
    have h₂ : (2 : k) = 0 := by
      simpa only [Nat.cast_two] using (CharP.cast_eq_zero_iff k p 2).mpr hdvd
    have hF : Fintype.card Fp = 2 := (ZMod.card p).trans hp₂
    exact Or.inr ⟨h₂, hF, hk, hn⟩

#print axioms traceZeroPrimeFieldRootTangency433

end LiftingAudit
