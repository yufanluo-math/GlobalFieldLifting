module

public import AChosenCyclotomicCoefficientRingEmbedsInEveryDeeperLayer433
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section


noncomputable section

namespace LiftingAudit

set_option Elab.async false
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.style.haveILetI false

variable (W E : Type) [CommRing W] [Field E] [Algebra W E]
local notation "order[" z "]" => shiftedCyclotomicCoefficientAlgebra433 W E z
local notation "coordinate[" z "]" => shiftedCyclotomicCoordinate433 W E z
local notation "ideal[" z "]" => Ideal.span ({coordinate[z]} : Set order[z])

/-- The literal embedding associated to compatible roots is continuous
for the two original uniformizer-adic topologies. This applies to the
coefficient map already used for the original local representations. -/
theorem theLiteralDeeperWittOrderInclusion_isContinuous433
    (z₀ z : E) (m : ℕ) (compatible : z ^ m = z₀) (f : order[z₀] →ₐ[W] order[z])
    (literal : ∀ x, (f x : E) = (x : E)) :
    letI : TopologicalSpace order[z₀] := (ideal[z₀]).adicTopology
    letI : TopologicalSpace order[z] := (ideal[z]).adicTopology
    Continuous f := by
  letI : WithIdeal order[z₀] := ⟨ideal[z₀]⟩
  letI : WithIdeal order[z] := ⟨ideal[z]⟩
  have formula : f coordinate[z₀] = (coordinate[z] + 1) ^ m - 1 := by
    apply Subtype.ext
    rw [literal]
    change z₀ - 1 = ((z - 1) + 1) ^ m - 1
    rw [sub_add_cancel, compatible]
  let q := Ideal.Quotient.mk ideal[z]
  have zero : q coordinate[z] = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have image : f coordinate[z₀] ∈ ideal[z] := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q (f coordinate[z₀]) = 0
    rw [formula, map_sub, map_pow, map_add, zero, map_one, zero_add, one_pow, sub_self]
  have mapIdeal : (ideal[z₀]).map f.toRingHom ≤ ideal[z] := by
    rw [Ideal.map_span, Set.image_singleton]
    exact (Ideal.span_singleton_le_iff_mem _).mpr image
  exact (WithIdeal.uniformContinuous_of_map_le (f := f.toRingHom) mapIdeal).continuous

#print axioms theLiteralDeeperWittOrderInclusion_isContinuous433

end LiftingAudit
