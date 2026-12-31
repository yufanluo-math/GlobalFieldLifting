module

public import FunctionFieldRestrictedLocalization
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section


/-! An actual inertia group fixes every prime-to-residue-characteristic
Kummer root of a valuation unit. This holds at every finite precision. -/

noncomputable section

namespace LiftingAudit

open IsLocalRing FunctionFieldRestrictedLocalization

private theorem root_eq_one_of_residue {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] (n : ℕ) (hn : (n : ResidueField R) ≠ 0)
    (z : R) (hpow : z ^ n = 1) (hres : residue R z = 1) : z = 1 := by
  let s := ∑ i ∈ Finset.range n, z ^ i
  have hsr : residue R s = n := by
    simp [s, map_sum, map_pow, hres]
  have hs : s ≠ 0 := by
    intro h
    exact hn (hsr.symm.trans (by rw [h, map_zero]))
  have hz : s * (z - 1) = 0 := by
    rw [geom_sum_mul, hpow, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs)

theorem eq_of_residue_eq_of_unit_powers_eq {R : Type*} [CommRing R] [IsDomain R]
    [IsLocalRing R] (n : ℕ) (hn : (n : ResidueField R) ≠ 0)
    {x y : R} (hy : IsUnit y) (hpow : x ^ n = y ^ n) (hres : residue R x = residue R y) :
    x = y := by
  obtain ⟨u, rfl⟩ := hy
  have hunit : (↑u : R) * (↑u⁻¹ : R) = 1 := by simp
  have h : x * (↑u⁻¹ : R) = 1 := root_eq_one_of_residue n hn _ (by
    rw [mul_pow, hpow, ← mul_pow, hunit, one_pow]) (by
    rw [map_mul, hres, ← map_mul, hunit, map_one])
  calc
    x = (x * (↑u⁻¹ : R)) * (↑u : R) := by rw [mul_assoc]; simp
    _ = (↑u : R) := by rw [h, one_mul]

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem valuationInertia_fixes_unit_kummer_root (w : ValuationSubring L)
    (n : ℕ) (hn : (n : ResidueField w) ≠ 0) (u : K) (x : L)
    (hu : w.valuation (algebraMap K L u) = 1)
    (hx : x ^ n = algebraMap K L u)
    (σ : w.decompositionSubgroup K) (hσ : σ ∈ w.inertiaSubgroup K) :
    σ.1 x = x := by
  have hn' : n ≠ 0 := fun h => hn (by simp [h])
  have hval : w.valuation x = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hn').mp
    rw [← map_pow, hx, hu]
  let y : w := ⟨x, w.mem_of_valuation_le_one x hval.le⟩
  have hy : IsUnit y := (w.valuation_eq_one_iff y).mpr hval
  have hp : (σ • y) ^ n = y ^ n := by
    apply Subtype.ext
    change (σ.1 x) ^ n = x ^ n
    rw [← map_pow, hx, AlgEquiv.commutes]
  have hr : residue w (σ • y) = residue w y := by
    rw [IsLocalRing.ResidueField.residue_smul]
    exact congrArg (fun e : RingAut (ResidueField w) => e (residue w y)) hσ
  exact congrArg Subtype.val (eq_of_residue_eq_of_unit_powers_eq n hn hy hp hr)

theorem absoluteValuationInertia_fixes_unit_kummer_root (w : ValuationSubring (SeparableClosure K))
    (n : ℕ) (hn : (n : ResidueField w) ≠ 0) (u : K) (x : SeparableClosure K)
    (hu : w.valuation (algebraMap K (SeparableClosure K) u) = 1)
    (hx : x ^ n = algebraMap K (SeparableClosure K) u)
    (σ : Absolute K) (hσ : σ ∈ inertia K w) :
    σ x = x := by
  obtain ⟨τ, hτ, rfl⟩ := hσ
  exact valuationInertia_fixes_unit_kummer_root w n hn u x hu hx τ hτ

#print axioms eq_of_residue_eq_of_unit_powers_eq
#print axioms absoluteValuationInertia_fixes_unit_kummer_root

end LiftingAudit
