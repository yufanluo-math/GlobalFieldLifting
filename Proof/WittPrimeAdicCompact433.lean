module

public import CompactAdicFiniteQuotients433
public import Mathlib.RingTheory.WittVector.Complete

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Finite k] [CharP k p]

local notation "W" => WittVector p k
local notation "J" => Ideal.span ({(p : W)} : Set W)

/-- The literal prime-power Witt quotient is finite, by its identification
with the corresponding truncated Witt ring. -/
theorem witt_finite_primePowerQuotient433 (n : ℕ) : Finite (W ⧸ J ^ n) := by
  let t := WittVector.truncate (p := p) (R := k) n
  have hker : J ^ n = RingHom.ker t := by
    ext x
    rw [Ideal.span_singleton_pow, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
      WittVector.mem_ker_truncate]
  have ht : Function.Surjective t := WittVector.truncate_surjective (p := p) n k
  let e := RingHom.quotientKerEquivOfSurjective ht
  let : Fintype k := Fintype.ofFinite k
  have hFinite : Finite (W ⧸ RingHom.ker t) := Finite.of_injective e e.injective
  rw [hker]
  exact hFinite

/-- The actual prime-adic Witt topology is compact for a finite residue
field. -/
theorem witt_compactSpace_primeAdic433
    [UniformSpace W] [IsUniformAddGroup W] [IsTopologicalRing W] (hW : IsAdic J) :
    CompactSpace W :=
  compactSpace_of_complete_adic_finite_quotients433 J hW (witt_finite_primePowerQuotient433 p k)

#print axioms witt_finite_primePowerQuotient433
#print axioms witt_compactSpace_primeAdic433

end LiftingCharZero.PadicFixedDeterminant
