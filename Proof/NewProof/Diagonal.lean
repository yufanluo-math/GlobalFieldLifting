module

public import NewProof.DiagonalExtendTests
public import NewProof.DiagonalDetection
public import NewProof.DiagonalIntegral

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The choice of window in Section 7

The constants depend only on the index set, the chosen first index
and the residue field. In particular the power of p is selected
before any mixed-characteristic coefficient field or matrix lift.
Use diagonal_detection with the returned LevelBounds.
-/
noncomputable section
namespace NewProof.Diagonal
open PowerSeries
open scoped PowerSeries.WithPiTopology

variable {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n)
    (k : Type*) [Field k] [Finite k] [TopologicalSpace k] [DiscreteTopology k]

theorem all_bounds : ∃ b c : ℕ, ∀ w : ℕ, LevelBounds k i₀ b c w :=
  diagonal_integral i₀

theorem window_length (p : ℕ) [Fact p.Prime] :
    ∃ w b c : ℕ, (∃ r : ℕ, w = p^r) ∧ 2 ≤ w ∧ b+c ≤ w-1 ∧ LevelBounds k i₀ b c w := by
  obtain ⟨b,c,h⟩ := all_bounds i₀ k
  have he (j : ℕ) : j+1 ≤ p^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have h₂ : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
      have hl := Nat.mul_le_mul_left (p^j) h₂
      omega
  have hm := he (b+c+1)
  exact ⟨_,b,c,⟨b+c+1,rfl⟩,by omega,by omega,h _⟩

#print axioms all_bounds
#print axioms window_length
#print axioms diagonal_detection
end NewProof.Diagonal
