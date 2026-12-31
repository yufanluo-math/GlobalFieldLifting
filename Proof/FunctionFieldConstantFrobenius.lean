module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import FunctionFieldConstantExact
public import GroundTheory.ProfiniteCohomology.ProcyclicDefs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section


noncomputable section

namespace LiftingAudit.FunctionFieldConstantFrobenius

open Polynomial IntermediateField FunctionFieldRestrictedLocalization
open FunctionFieldConstantExact GroundTheory.ProfCoh

universe u

variable (k : Type u) [Field k] [Fintype k]

/-- Literal norm-power arithmetic Frobenius of the finite constants. -/
def arithmeticFrobenius : Absolute k :=
  FiniteField.frobeniusAlgEquivOfAlgebraic k (SeparableClosure k)

private theorem mem_base_of_frobenius_fixed (x : SeparableClosure k)
    (hx : arithmeticFrobenius k x = x) : x ∈ (⊥ : IntermediateField k (SeparableClosure k)) := by
  let p : k[X] := X ^ Fintype.card k - X
  have hp0 : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ Fintype.one_lt_card
  have hRoots : p.roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X k
  have hs : p.Splits := splits_iff_card_roots.mpr (by
    rw [hRoots]
    change (Finset.univ : Finset k).card = (X ^ Fintype.card k - (X : k[X])).natDegree
    rw [Finset.card_univ, FiniteField.X_pow_card_sub_X_natDegree_eq _ Fintype.one_lt_card])
  have hx' : x ^ Fintype.card k = x := by
    simpa only [arithmeticFrobenius, FiniteField.coe_frobeniusAlgEquivOfAlgebraic] using hx
  have hr : x ∈ (p.map (algebraMap k (SeparableClosure k))).roots := by
    apply (mem_roots_map hp0).mpr
    change eval₂ (algebraMap k (SeparableClosure k)) x (X ^ Fintype.card k - X) = 0
    rw [eval₂_sub, eval₂_pow, eval₂_X, hx', sub_self]
  rw [hs.roots_map (algebraMap k (SeparableClosure k)), hRoots] at hr
  obtain ⟨y, -, hy⟩ := Multiset.mem_map.mp hr
  exact mem_bot.mpr ⟨y, hy⟩

/-- The actual arithmetic Frobenius generates a dense subgroup of the
absolute Galois group of the finite constants. -/
theorem topologicalGenerator : IsTopologicalGenerator (arithmeticFrobenius k) := by
  let H := (Subgroup.zpowers (arithmeticFrobenius k)).topologicalClosure
  let Hc : ClosedSubgroup (Absolute k) := ⟨H, Subgroup.isClosed_topologicalClosure _⟩
  have hF : fixedField H = (⊥ : IntermediateField k (SeparableClosure k)) := by
    apply le_antisymm _ bot_le
    intro x hx
    exact mem_base_of_frobenius_fixed k x ((mem_fixedField_iff H x).mp hx _
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)))
  have hH : H = ⊤ := by
    change Hc.toSubgroup = ⊤
    rw [← InfiniteGalois.fixingSubgroup_fixedField Hc]
    change (fixedField H).fixingSubgroup = ⊤
    rw [hF, fixingSubgroup_bot]
  intro x
  change x ∈ (H : Set (Absolute k))
  rw [hH]
  trivial

/-- An arithmetic Frobenius lift exists in the same restricted group
when the constants are full. -/
theorem exists_frobenius_lift (K P : Type u) [Field K] [Algebra k K]
    (valuations : P → ValuationSubring (SeparableClosure K)) (S : Set P)
    (full : ∀ a : K, IsAlgebraic k a → a ∈ Set.range (algebraMap k K)) :
    ∃ g : Restricted K P valuations S, arithmetic k K P valuations S g = arithmeticFrobenius k :=
  arithmetic_surjective k K P valuations S full _

#print axioms topologicalGenerator
#print axioms exists_frobenius_lift

end LiftingAudit.FunctionFieldConstantFrobenius
