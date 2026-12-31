module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.Tactic

@[expose] public section


noncomputable section

open scoped BigOperators

namespace LiftingCharZero.CHT

open Polynomial IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- The principal units have no torsion of order invertible in the
coefficient ring. A geometric sum gives the exact cancellation. -/
theorem principal_unit_pow_eq_one
    (n : ℕ) (hn : IsUnit (n : R)) (a : R)
    (ha : residue R a = 1) (hp : a^n = 1) : a = 1 := by
  let b := ∑ i ∈ Finset.range n, a^i
  have hb : IsUnit b := by
    apply isUnit_of_map_unit (residue R)
    change IsUnit (residue R (∑ i ∈ Finset.range n, a^i))
    rw [map_sum]
    simpa only [map_pow, ha, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_natCast]
      using hn.map (residue R)
  have hzero : b * (a-1) = 0 := by
    change (∑ i ∈ Finset.range n, a^i)*(a-1) = 0
    rw [geom_sum_mul, hp, sub_self]
  exact sub_eq_zero.mp (hb.mul_left_cancel (hzero.trans (mul_zero _).symm))

/-- Existence of an n-th root among the principal units at the
invertible derivative n. The root is obtained in the actual ring by
the monic Henselian lifting property. -/
theorem principal_unit_has_pow_root
    [HenselianRing R (maximalIdeal R)]
    (n : ℕ) (hn : 0 < n) (hunit : IsUnit (n : R))
    (u : Rˣ) (hu : residue R (u : R) = 1) :
    ∃ a : Rˣ, residue R (a : R) = 1 ∧ a^n = u := by
  let f : R[X] := X^n - C (u : R)
  have monic : f.Monic := monic_X_pow_sub_C _ hn.ne'
  have hzero : f.eval 1 ∈ maximalIdeal R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change residue R (f.eval 1) = 0
    simp [f, hu]
  have hderiv : IsUnit ((Ideal.Quotient.mk (maximalIdeal R)) (f.derivative.eval 1)) := by
    have he : f.derivative.eval 1 = (n : R) := by simp [f, Polynomial.derivative_X_pow]
    rw [he]
    exact hunit.map _
  obtain ⟨a, ha, hρ⟩ := HenselianRing.is_henselian f monic 1 hzero hderiv
  have hρ' : residue R a = 1 := by
    have h : residue R (a-1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hρ
    rwa [map_sub, map_one, sub_eq_zero] at h
  have hUa : IsUnit a := by
    apply isUnit_of_map_unit (residue R)
    rw [hρ']
    exact isUnit_one
  refine ⟨hUa.unit, ?_, ?_⟩
  · rwa [IsUnit.unit_spec]
  · apply Units.ext
    change ((hUa.unit : R))^n = (u : R)
    rw [IsUnit.unit_spec]
    exact sub_eq_zero.mp (by simpa [Polynomial.IsRoot, f] using ha)

section Witt

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [Finite k]

local notation "W" => WittVector p k

local instance : IsDiscreteValuationRing W := WittVector.isDiscreteValuationRing

theorem witt_p_span_is_maximalIdeal : Ideal.span ({(p : W)} : Set W) = maximalIdeal W := by
  let q := WittVector.constantCoeff (p := p) (R := k)
  have sq : Function.Surjective q := fun a => ⟨WittVector.teichmuller p a, WittVector.teichmuller_coeff_zero p a⟩
  have hKer : Ideal.span ({(p : W)} : Set W) = RingHom.ker q := by
    ext x
    rw [RingHom.mem_ker]
    exact WittVector.mem_span_p_iff_coeff_zero_eq_zero x
  exact hKer.trans (IsLocalRing.ker_eq_maximalIdeal q sq)

theorem witt_ideal_henselian : HenselianRing W (maximalIdeal W) := by
  rw [← witt_p_span_is_maximalIdeal p k]
  infer_instance

/-- The invertible-degree root needed for determinant normalization of
a Witt constituent, including in residue characteristic two. -/
theorem witt_principal_unit_has_pow_root
    (n : ℕ) (hn : 0 < n) (hunit : ¬ p ∣ n)
    (u : Wˣ) (hu : WittVector.constantCoeff (p := p) (u : W) = 1) :
    ∃ a : Wˣ, WittVector.constantCoeff (p := p) (a : W) = 1 ∧ a^n = u := by
  let q := WittVector.constantCoeff (p := p) (R := k)
  let : HenselianRing W (maximalIdeal W) := witt_ideal_henselian p k
  have hunit' : IsUnit (n : W) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    change q (n : W) ≠ 0
    rw [map_natCast]
    exact fun h => hunit ((CharP.cast_eq_zero_iff k p n).mp h)
  have residue_eq (a : W) : residue W a = 1 ↔ q a = 1 := by
    have he : residue W (a-1) = 0 ↔ q (a-1) = 0 := by
      rw [show residue W (a-1) = 0 ↔ a-1 ∈ maximalIdeal W from Ideal.Quotient.eq_zero_iff_mem,
        ← witt_p_span_is_maximalIdeal p k]
      exact WittVector.mem_span_p_iff_coeff_zero_eq_zero _
    simpa only [map_sub, map_one, sub_eq_zero] using he
  obtain ⟨a, ha, hn'⟩ := principal_unit_has_pow_root n hn hunit' u ((residue_eq (u : W)).mpr hu)
  exact ⟨a, (residue_eq (a : W)).mp ha, hn'⟩

end Witt

#print axioms principal_unit_pow_eq_one
#print axioms principal_unit_has_pow_root
#print axioms witt_p_span_is_maximalIdeal
#print axioms witt_principal_unit_has_pow_root

end LiftingCharZero.CHT
