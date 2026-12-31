module

public import TraceZeroRootTestForm433
public import TraceZeroAlternatingScalar433

@[expose] public section


/-! Classification of the underlying alternating forms in Proposition
4.2 on the actual trace-zero module with prime-field values. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option maxHeartbeats 650000

variable {k : Type*} [Field k] [Fintype k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "Mat" n:max => Matrix (Fin n) (Fin n) k
local notation "sl" n:max => LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra

omit [Fintype k] in
theorem traceZeroTwo_ne_zero_of_prime_ne_two433 (hp : p ≠ 2) : (2 : k) ≠ 0 := by
  intro h
  have hcast : ((2 : ℕ) : k) = 0 := by simpa only [Nat.cast_two] using h
  have hp' : p.Prime := Fact.out
  exact hp ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff k p 2).mp hcast))

omit [Fintype k] [Fact (Nat.Prime p)] in
theorem traceZeroTwo_eq_zero_of_prime_two433 (hp : p = 2) : (2 : k) = 0 := by
  have hd : p ∣ (2 : ℕ) := by rw [hp]
  simpa only [Nat.cast_two] using (CharP.cast_eq_zero_iff k p 2).mpr hd

theorem traceZeroOneLayerAlternating433 (n : ℕ)
    (h : (Odd p ∧ 2 ≤ n ∧ 5 ≤ Fintype.card k) ∨ (p = 2 ∧ 3 ≤ n ∧ 8 ≤ Fintype.card k))
    (β : sl n →+ sl n →+ P) :
    ((∀ X : sl n, β X X = 0) ∧ ∀ X Y : sl n,
      X.1 ∈ traceZeroMatrixRoots (Fin n) k → Y.1 * X.1 = X.1 * Y.1 → β X Y = 0) ↔
      ∃ (A : Mat n) (c : k), (p = 2 ∨ c = 0) ∧
        ∀ X Y : sl n, β X Y = traceZeroBracketAndTrace433 p A c X Y := by
  constructor
  · rintro ⟨hAlt, hVan⟩
    have hn : 2 ≤ n := by
      rcases h with ⟨_, hn, _⟩ | ⟨_, hn, _⟩ <;> omega
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := fun he => by
      have hv := congrArg Fin.val he
      change (0 : ℕ) = 1 at hv
      omega
    obtain ⟨A, c, hF⟩ := traceZeroRootTestForm_formula433 p n i h β hVan
    refine ⟨A, c, ?_, hF⟩
    by_cases hp : p = 2
    · exact Or.inl hp
    · refine Or.inr (traceZeroAlternatingScalar_eq_zero433 p i j hij
        (traceZeroTwo_ne_zero_of_prime_ne_two433 (k := k) p hp) c ?_)
      intro X
      have hXX := hF X X
      rw [hAlt, sub_self, Matrix.zero_mul, Matrix.trace_zero, map_zero, zero_add] at hXX
      exact hXX.symm
  · rintro ⟨A, c, hc, hF⟩
    have hc' : (2 : k) = 0 ∨ c = 0 := hc.imp (traceZeroTwo_eq_zero_of_prime_two433 p) id
    constructor
    · intro X
      rw [hF]
      exact traceZeroBracketAndTrace_alternating433 p A c hc' X
    · intro X Y hX hY
      rw [hF]
      exact traceZeroBracketAndTrace_vanishes433 p A c hc' X Y hX.2.2 hY

#print axioms traceZeroOneLayerAlternating433

end LiftingAudit
