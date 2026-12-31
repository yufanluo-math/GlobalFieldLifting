module
public import Mathlib

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section


/-! A quadratic character of an actual Galois group is represented by a
Kummer square root. In the nontrivial case, subtract the conjugate of
a moved element in the fixed field of the character kernel. -/

noncomputable section

namespace LiftingAudit

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

private theorem zmod_two_eq_one_of_ne_zero (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by
  apply ZMod.val_injective
  have hlt := a.val_lt
  have hn : a.val ≠ 0 := fun e => ha (ZMod.val_injective 2 (e.trans ZMod.val_zero.symm))
  rw [ZMod.val_one 2]
  omega

private theorem quadratic_value_eq_of_ne_one {a b : Multiplicative (ZMod 2)}
    (ha : a ≠ 1) (hb : b ≠ 1) : a = b := by
  change a.toAdd = b.toAdd
  rw [zmod_two_eq_one_of_ne_zero _ ha, zmod_two_eq_one_of_ne_zero _ hb]

private theorem quadratic_value_sq (a : Multiplicative (ZMod 2)) : a * a = 1 := by
  by_cases h : a = 1
  · rw [h, one_mul]
  · change a.toAdd + a.toAdd = 0
    rw [zmod_two_eq_one_of_ne_zero _ h]
    decide

theorem exists_kummer_square_for_quadratic_character
    (χ : Gal(L/K) →* Multiplicative (ZMod 2)) (hc : IsLocallyConstant χ) :
    ∃ (u : K) (x : L), x ≠ 0 ∧ x ^ 2 = algebraMap K L u ∧
      ∀ g, g x = (-1 : L) ^ (χ g).toAdd.val * x := by
  by_cases hχ : ∀ g, χ g = 1
  · refine ⟨1, 1, one_ne_zero, by simp, fun g => ?_⟩
    rw [hχ g]
    simp
  push Not at hχ
  obtain ⟨g, hg⟩ := hχ
  have hclosed : IsClosed (χ.ker : Set Gal(L/K)) :=
    χ.ker.isClosed_of_isOpen (IsLocallyConstant.iff_isOpen_fiber.mp hc 1)
  let E := IntermediateField.fixedField χ.ker
  have hE : E.fixingSubgroup = χ.ker := InfiniteGalois.fixingSubgroup_fixedField ⟨_, hclosed⟩
  have hgE : g ∉ E.fixingSubgroup := fun h => hg (MonoidHom.mem_ker.mp (hE ▸ h))
  rw [IntermediateField.mem_fixingSubgroup_iff] at hgE
  push Not at hgE
  obtain ⟨y, hy, hgy⟩ := hgE
  have heval (a b : Gal(L/K)) (h : χ a = χ b) : a y = b y := by
    have hk : a⁻¹ * b ∈ χ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    have he := (IntermediateField.mem_fixedField_iff χ.ker y).mp hy (a⁻¹ * b) hk
    have ha := congrArg a he
    change a (a.symm (b y)) = a y at ha
    exact (by simpa only [AlgEquiv.apply_symm_apply] using ha : b y = a y).symm
  let x := y - g y
  have hx : x ≠ 0 := fun h => hgy (sub_eq_zero.mp h).symm
  have hgx : g x = -x := by
    have hpy : g (g y) = y := by
      exact heval (g * g) 1 (by rw [map_mul, map_one, quadratic_value_sq])
    change g (y - g y) = -(y - g y)
    rw [map_sub, hpy, neg_sub]
  have hcases (h : Gal(L/K)) :
      h x = (-1 : L) ^ (χ h).toAdd.val * x := by
    by_cases hh : χ h = 1
    · have hy₁ : h y = y := heval h 1 (hh.trans (map_one χ).symm)
      have hy₂ : h (g y) = g y := heval (h * g) g (by rw [map_mul, hh, one_mul])
      change h (y - g y) = _
      rw [map_sub, hy₁, hy₂, hh]
      simp [x]
    · have hhg := quadratic_value_eq_of_ne_one hh hg
      have hy₁ : h y = g y := heval h g hhg
      have hy₂ : h (g y) = g (g y) := heval (h * g) (g * g) (by rw [map_mul, map_mul, hhg])
      have hxg : h x = g x := by
        change h (y - g y) = g (y - g y)
        rw [map_sub, map_sub, hy₁, hy₂]
      have hval : (χ h).toAdd.val = 1 := by
        exact (congrArg ZMod.val (zmod_two_eq_one_of_ne_zero (χ h).toAdd hh)).trans (ZMod.val_one 2)
      rw [hxg, hgx, hval, pow_one, neg_one_mul]
  have hfix : ∀ h : Gal(L/K), h (x ^ 2) = x ^ 2 := by
    intro h
    rw [map_pow, hcases, mul_pow, ← pow_mul, mul_comm (χ h).toAdd.val,
      pow_mul]
    simp
  obtain ⟨u, hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (x ^ 2)).mpr hfix
  exact ⟨u, x, hx, hu.symm, hcases⟩

#print axioms exists_kummer_square_for_quadratic_character

end LiftingAudit
