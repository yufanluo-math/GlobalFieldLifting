module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import FunctionFieldRestrictedLocalization
public import Mathlib.FieldTheory.Finite.Valuation
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section


noncomputable section

namespace LiftingAudit.FunctionFieldConstantExact

open IsLocalRing IntermediateField GroundTheory.ProfCoh FunctionFieldRestrictedLocalization

universe u

set_option maxHeartbeats 2000000
set_option maxSynthPendingDepth 1

variable (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K]

local notation "E" => SeparableClosure k
local notation "Ω" => SeparableClosure K

local instance : Algebra k (SeparableClosure K) :=
  IntermediateField.algebra' (R' := k) (separableClosure K (AlgebraicClosure K))

local instance : IsScalarTower k K (SeparableClosure K) :=
  IntermediateField.isScalarTower (R := k) (separableClosure K (AlgebraicClosure K))

/-- Compatible embedding of the actual separable constant closure. -/
def constantEmbedding : SeparableClosure k →ₐ[k] SeparableClosure K := by
  letI : IsSepClosed Ω := IsSepClosure.sep_closed K
  exact IsSepClosed.lift

local notation "ι" => constantEmbedding k K

/-- Absolute restriction from the function field to its constant field. -/
def absoluteConstants : Absolute K →ₜ* Absolute k :=
  ⟨decompHom K ι, continuous_decompHom ι⟩

/-- The absolute geometric kernel is exactly the pointwise stabilizer
of the embedded separable constant closure. -/
theorem absoluteConstants_ker_iff (g : Absolute K) :
    g ∈ (absoluteConstants k K).toMonoidHom.ker ↔ ∀ x : E, g (ι x) = ι x := by
  constructor
  · intro hg x
    have h : absoluteConstants k K g = 1 := hg
    exact (decompHom_apply ι g x).symm.trans (congrArg (fun a : Absolute k => ι (a x)) h)
  · intro h
    change absoluteConstants k K g = 1
    apply AlgEquiv.ext
    intro x
    exact (ι).injective ((decompHom_apply ι g x).trans (h x))

private theorem constants_mem (w : ValuationSubring (SeparableClosure K)) (x : SeparableClosure k) :
    ι x ∈ w := by
  let B : IntermediateField k (SeparableClosure k) := k⟮x⟯
  let : FiniteDimensional k B := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral x)
  let : Finite B := Module.finite_of_finite k
  let j : B →+* Ω := ((ι).comp B.val).toRingHom
  let : Algebra B Ω := j.toAlgebra
  apply (w.valuation_le_one_iff _).mp
  have h := FiniteField.valuation_algebraMap_le_one w.valuation (AdjoinSimple.gen k x)
  change w.valuation (ι ((AdjoinSimple.gen k x : B) : E)) ≤ 1 at h
  simpa only [AdjoinSimple.coe_gen] using h

private def constantsIntoValuation (w : ValuationSubring (SeparableClosure K)) :
    SeparableClosure k →+* w :=
  (ι).toRingHom.codRestrict w.toSubring (constants_mem k K w)

/-- The absolute arithmetic quotient kills every genuine valuation inertia. -/
theorem inertia_fixes_constants (w : ValuationSubring (SeparableClosure K))
    {g : Absolute K} (hg : g ∈ inertia K w) : absoluteConstants k K g = 1 := by
  obtain ⟨a, ha, rfl⟩ := hg
  let j := constantsIntoValuation k K w
  let r := (residue w).comp j
  apply AlgEquiv.ext
  intro x
  apply r.injective
  have hh : j (absoluteConstants k K a.val x) = a • j x := by
    apply Subtype.ext
    exact decompHom_apply ι a.val x
  change residue w (j (absoluteConstants k K a.val x)) = residue w (j x)
  rw [hh]
  let e := MulSemiringAction.toRingAut (w.decompositionSubgroup K) (ResidueField w)
  have he : e a = 1 := ha
  change e a (residue w (j x)) = residue w (j x)
  rw [he]
  rfl

/-- Fullness of the constants makes absolute arithmetic restriction
surjective. The closed image fixes precisely the bottom field. -/
theorem absoluteConstants_surjective
    (full : ∀ a : K, IsAlgebraic k a → a ∈ Set.range (algebraMap k K)) :
    Function.Surjective (absoluteConstants k K) := by
  let r := absoluteConstants k K
  have closedR : IsClosed (r.toMonoidHom.range : Set (Absolute k)) := by
    change IsClosed (Set.range r)
    exact (isCompact_range r.continuous).isClosed
  let H : ClosedSubgroup (Absolute k) := ⟨r.toMonoidHom.range, closedR⟩
  have hF : fixedField H.toSubgroup = (⊥ : IntermediateField k E) := by
    apply le_antisymm _ bot_le
    intro x hx
    have hfix (g : Absolute K) : g (ι x) = ι x := by
      have h : r g x = x := (mem_fixedField_iff H.toSubgroup x).1 hx (r g) ⟨g, rfl⟩
      rw [← decompHom_apply ι g x]
      exact congrArg ι h
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (ι x)).2 hfix
    have hi : IsAlgebraic k (ι x) :=
      IsAlgebraic.algHom ι (Algebra.IsAlgebraic.isAlgebraic (R := k) x)
    rw [← ha] at hi
    have haAlg : IsAlgebraic k a :=
      (isAlgebraic_algebraMap_iff (algebraMap K Ω).injective).mp hi
    obtain ⟨b, hb⟩ := full a haAlg
    refine mem_bot.mpr ⟨b, (ι).injective ?_⟩
    change ι (algebraMap k E b) = ι x
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k K Ω, hb, ha]
  have topH : r.toMonoidHom.range = ⊤ := by
    change H.toSubgroup = ⊤
    rw [← InfiniteGalois.fixingSubgroup_fixedField H, hF, fixingSubgroup_bot]
  exact MonoidHom.range_eq_top.mp topH

variable (P : Type u) (valuations : P → ValuationSubring (SeparableClosure K)) (S : Set P)

private theorem ramificationKernel_le :
    ramificationKernel K P valuations S ≤ (absoluteConstants k K).toMonoidHom.ker := by
  apply Subgroup.topologicalClosure_minimal
  · apply Subgroup.normalClosure_le_normal
    rintro g ⟨v, _, hg⟩
    exact inertia_fixes_constants k K (valuations v) hg
  · exact isClosed_singleton.preimage (absoluteConstants k K).continuous

/-- The arithmetic quotient for the literal valuation-defined restricted
Galois group has the absolute constant Galois group as target. -/
def arithmetic : Restricted K P valuations S →ₜ* Absolute k :=
  ⟨QuotientGroup.lift _ (absoluteConstants k K).toMonoidHom (ramificationKernel_le k K P valuations S),
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (absoluteConstants k K).continuous⟩

/-- Its kernel is the image of the absolute automorphisms that fix the
chosen embedded separable constant closure. -/
theorem arithmetic_kernel : (arithmetic k K P valuations S).toMonoidHom.ker =
    (absoluteConstants k K).toMonoidHom.ker.map (projection K P valuations S).toMonoidHom := by
  ext g
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (ramificationKernel K P valuations S) g
  constructor
  · intro h
    exact ⟨a, h, rfl⟩
  · rintro ⟨b, hb, hbg⟩
    change arithmetic k K P valuations S (projection K P valuations S a) = 1
    rw [← show projection K P valuations S b = projection K P valuations S a from hbg]
    exact hb

theorem arithmetic_surjective
    (full : ∀ a : K, IsAlgebraic k a → a ∈ Set.range (algebraMap k K)) :
    Function.Surjective (arithmetic k K P valuations S) := by
  intro g
  obtain ⟨x, hx⟩ := absoluteConstants_surjective k K full g
  exact ⟨projection K P valuations S x, hx⟩

#print axioms inertia_fixes_constants
#print axioms absoluteConstants_ker_iff
#print axioms absoluteConstants_surjective
#print axioms arithmetic_kernel
#print axioms arithmetic_surjective

end LiftingAudit.FunctionFieldConstantExact
