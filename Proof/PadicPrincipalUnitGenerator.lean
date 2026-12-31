module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import FilteredCyclicGenerators
public import PrincipalUnitPowerDigits
public import LocalFieldRootDetection
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section


/-! The cyclotomic-coordinate subgroup in 1+p²ℤ_p has one
topological generator. The proof uses its actual leading digits. -/

noncomputable section

namespace LiftingAudit

open Filter Set Topology
open scoped Topology

variable (p : ℕ) [Fact p.Prime]

local notation "Zp" => ℤ_[p]
local notation "I" => principalAdicIdeal (p : Zp)
local notation "q" => principalUnitLevel (R := Zp) p
local notation "red" => PadicInt.toZMod (p := p)

private theorem padic_dvd_iff_reduction_zero (x : Zp) : (p : Zp) ∣ x ↔ red x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

private theorem padicUnitLeading_power (a : Zpˣ) (j : ℕ) (hj : 2 ≤ j)
    (x : Zp) (hx : a.val = 1 + (p : Zp) ^ j * x) (n : ℕ) :
    ∃ y : Zp, (a ^ (p ^ n)).val = 1 + (p : Zp) ^ (j + n) * y ∧ red y = red x := by
  induction n with
  | zero => exact ⟨x, by simpa, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy, hr⟩ := ih
    obtain ⟨z, hz, hd⟩ := principalUnit_pPower_digit p (j + n) (by omega) (a ^ (p ^ n)) hy
    refine ⟨z, ?_, ?_⟩
    · rwa [Nat.pow_succ, pow_mul]
    · have h0 := (padic_dvd_iff_reduction_zero p _).mp hd
      rw [map_sub, sub_eq_zero] at h0
      exact h0.trans hr

private theorem padicUnit_digit_div (a g : Zpˣ) (j : ℕ) (hj : 1 ≤ j) (x y : Zp)
    (ha : a.val = 1 + (p : Zp) ^ j * x) (hg : g.val = 1 + (p : Zp) ^ j * y)
    (hx : red x ≠ 0) :
    ∃ k : ℕ, q (j + 1) (g / a ^ k) = 1 := by
  let c : ZMod p := red y / red x
  let k := c.val
  have hk : red (y - (k : Zp) * x) = 0 := by
    rw [map_sub, map_mul, map_natCast, show (k : ZMod p) = c from ZMod.natCast_zmod_val c]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hx, sub_self]
  obtain ⟨z, hz⟩ := (padic_dvd_iff_reduction_zero p _).mpr hk
  refine ⟨k, ?_⟩
  rw [map_div, div_eq_one]
  apply Units.ext
  change principalAdicMk (p : Zp) (j + 1) g.val =
    principalAdicMk (p : Zp) (j + 1) (a.val ^ k)
  rw [hg, principalUnit_natPower_digit p j 1 hj a ha k]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (principalAdic_mem_pow_iff (p : Zp)).mpr
  refine ⟨z, ?_⟩
  calc
    _ = (p : Zp) ^ j * (y - (k : Zp) * x) := by ring
    _ = _ := by rw [hz, pow_succ, mul_assoc]

private theorem padicUnit_nonzero_digit (u : Zpˣ) (j : ℕ) (x : Zp)
    (hu : u.val = 1 + (p : Zp) ^ j * x) (h : q (j + 1) u ≠ 1) : red x ≠ 0 := by
  intro hx
  obtain ⟨y, rfl⟩ := (padic_dvd_iff_reduction_zero p x).mpr hx
  apply h
  apply (principalUnitLevel_one_iff p _ u).mpr
  exact ⟨y, by rw [hu, pow_succ, mul_assoc]⟩

variable (U : Subgroup (ℤ_[p]ˣ))

private abbrev padicUnitSubgroupLevel (m : ℕ) : Subgroup U :=
  MonoidHom.ker (MonoidHom.comp (principalUnitLevel (R := ℤ_[p]) p m) (Subgroup.subtype U))

local notation "B" => padicUnitSubgroupLevel p U

private theorem padicUnitCongruence_hasBasis (j : ℕ) :
    (𝓝 (1 : U)).HasBasis (fun _ : ℕ => True) fun n => (B (j + n) : Set U) := by
  have hI : IsAdic (principalAdicIdeal (p : ℤ_[p])) := by
    change IsAdic (Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p]))
    rw [← PadicInt.maximalIdeal_eq_span_p]
    exact LocalFieldRootDetection.maximalIdeal_isAdic ℤ_[p]
  let e : Zp × Zpᵐᵒᵖ ≃ₜ Zp × Zp :=
    (Homeomorph.refl Zp).prodCongr MulOpposite.opHomeomorph.symm
  let f : U → Zp × Zp := fun u => e (Units.embedProduct Zp u.val)
  have hf : IsInducing f :=
    e.isInducing.comp (Units.isInducing_embedProduct.comp IsInducing.subtypeVal)
  let V (m : ℕ) := (1 + ·) '' ((I ^ m : Ideal Zp) : Set Zp)
  have hb := (hI.hasBasis_nhds (1 : Zp)).prod_self
  rw [hf.nhds_eq_comap]
  change (comap f (𝓝 ((1 : Zp), (1 : Zp)))).HasBasis _ _
  rw [nhds_prod_eq]
  have hBV (m : ℕ) : f ⁻¹' (V m ×ˢ V m) = (B m : Set U) := by
    ext u
    change (u.val.val ∈ V m ∧ u.val⁻¹.val ∈ V m) ↔ q m u.val = 1
    have hm (v : Zpˣ) : v.val ∈ V m ↔ q m v = 1 := by
      rw [principalUnitLevel_one_iff_sub_mem]
      constructor
      · rintro ⟨z, hz, he⟩
        rw [← he, add_sub_cancel_left]
        exact hz
      · intro hv
        refine ⟨v.val - 1, hv, ?_⟩
        change 1 + (v.val - 1) = v.val
        rw [add_comm, sub_add_cancel]
    rw [hm u.val, hm u.val⁻¹, map_inv]
    simp
  apply (hb.comap f).to_hasBasis
  · intro n _
    refine ⟨n, trivial, ?_⟩
    rw [hBV n]
    intro u hu
    change q n u.val = 1
    change q (j + n) u.val = 1 at hu
    rw [← principalUnitLevel_reduce p (show n ≤ j + n by omega) u.val, hu, map_one]
  · intro n _
    exact ⟨j + n, trivial, (hBV (j + n)).le⟩

theorem padicPrincipalUnit_exists_generator (hU : U ≤ (q 2).ker) :
    ∃ a : U, (Subgroup.zpowers a).topologicalClosure = ⊤ := by
  classical
  by_cases hn : ∃ u : U, u ≠ 1
  · obtain ⟨u, hu⟩ := hn
    have hviolation : ∃ n : ℕ, ∃ a : U, q (n + 3) a.val ≠ 1 := by
      by_contra! h
      apply hu
      apply Subtype.ext
      apply Units.ext
      change u.val.val = 1
      apply sub_eq_zero.mp
      have hz : u.val.val - 1 ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal Zp ^ n := by
        apply Ideal.mem_iInf.mpr
        intro n
        have hq : q n u.val = 1 := by
          rw [← principalUnitLevel_reduce p (show n ≤ n + 3 by omega) u.val, h n u, map_one]
        rw [PadicInt.maximalIdeal_eq_span_p]
        exact (principalUnitLevel_one_iff_sub_mem p n u.val).mp hq
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top', Ideal.mem_bot] at hz
      exact hz
    let n := Nat.find hviolation
    let j := n + 2
    obtain ⟨a, ha⟩ := Nat.find_spec hviolation
    have hall (g : U) : q j g.val = 1 := by
      cases hn' : n with
      | zero => exact (show j = 2 by simp [j, hn']) ▸ hU g.prop
      | succ m =>
        change q (n + 2) g.val = 1
        rw [hn']
        by_contra hg
        exact Nat.find_min hviolation (show m < Nat.find hviolation by omega) ⟨g, hg⟩
    obtain ⟨x, hx⟩ := (principalUnitLevel_one_iff p j a.val).mp (hall a)
    have hx₀ := padicUnit_nonzero_digit p a.val j x hx ha
    refine ⟨a, topologicalClosure_zpowers_eq_top_of_digits (fun k => B (j + k)) a
      (padicUnitCongruence_hasBasis p U j) ?_ ?_⟩
    · ext z
      exact iff_of_true (hall z) (Subgroup.mem_top _)
    · intro k g hg
      obtain ⟨y, hy⟩ := (principalUnitLevel_one_iff p (j + k) g.val).mp hg
      obtain ⟨w, hw, hred⟩ := padicUnitLeading_power p a.val j (by omega) x hx k
      obtain ⟨l, hl⟩ := padicUnit_digit_div p (a.val ^ (p ^ k)) g.val (j + k)
        (by omega) w y hw hy (hred.symm ▸ hx₀)
      refine ⟨((p ^ k * l : ℕ) : ℤ), ?_⟩
      change q (j + (k + 1)) (g.val / a.val ^ ((p ^ k * l : ℕ) : ℤ)) = 1
      rwa [zpow_natCast, pow_mul]
  · refine ⟨1, eq_top_iff.mpr fun a _ => ?_⟩
    have h : a = 1 := not_ne_iff.mp (fun h => hn ⟨a, h⟩)
    exact h.symm ▸ (Subgroup.zpowers (1 : U)).topologicalClosure.one_mem

#print axioms padicPrincipalUnit_exists_generator

end LiftingAudit
