module

public import NewProof.DiagonalRoots

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A single root in arbitrary characteristic

The two ratios ℓ and ℓ² suffice. The determinant controlling the reverse
root and diagonal difference factors as (ℓ−1)(ℓ³−1). No division by 2, 3
or the rank is used.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix

variable {n G F : Type*} [DecidableEq n] [Fintype n] [Group G] [Field F]
  {σ : G →* GL n F} {f : G → Matrix n n F}
  {a b u : G} {v w : n → F} {x y : F} {i j : n}

def Ratio (σ : G →* GL n F) (i j : n) (l : F) : Prop :=
  ∃ a : G, ∃ v : n → F, (σ a).val = diagonal v ∧ v i / v j = l

structure Torus (σ : G →* GL n F) : Prop where
  scales : ∀ i j, i ≠ j → ∃ l : F, Ratio σ i j l ∧ l ≠ 0 ∧ l ≠ 1 ∧ l^2 ≠ 1 ∧ l^3 ≠ 1
  masks : ∀ i j, i ≠ j → ∀ k l, k ≠ l → ¬(i = k ∧ j = l) → ¬(j = k ∧ i = l) →
    ∃ a : G, ∃ v : n → F, (σ a).val = diagonal v ∧ v i / v j = 1 ∧ v k / v l ≠ 1

theorem Torus.separates (t : Torus σ) : Separates σ := by
  intro i j hij
  obtain ⟨l, ⟨a, v, ha, he⟩, _, hl, _⟩ := t.scales i j hij
  exact ⟨a, v, ha, he ▸ hl⟩

theorem Ratio.sq {l : F} (h : Ratio σ i j l) : Ratio σ i j (l^2) := by
  obtain ⟨a, v, ha, rfl⟩ := h
  refine ⟨a*a, fun k => v k * v k, ?_, ?_⟩
  · rw [map_mul, Units.val_mul, ha, diagonal_mul_diagonal]
  · rw [div_pow, pow_two, pow_two]

theorem root_product (inj : Function.Injective σ) (hij : i ≠ j)
    (ha : (σ a).val = transvection i j x) (hb : (σ b).val = transvection i j y)
    (hu : (σ u).val = transvection i j (x+y)) : a*b = u := by
  apply inj
  apply Units.ext
  rw [map_mul, Units.val_mul, ha, hb, hu, transvection_mul_transvection_same i j hij]

theorem roots_commute (inj : Function.Injective σ) (hij : i ≠ j)
    (ha : (σ a).val = transvection i j x) (hb : (σ b).val = transvection i j y) :
    a*b = b*a := by
  apply inj
  apply Units.ext
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ha, hb,
    transvection_mul_transvection_same i j hij, transvection_mul_transvection_same i j hij, add_comm]

theorem scale_root (ha : (σ a).val = diagonal v) (hu : (σ u).val = transvection i j x) :
    (σ (a*u*a⁻¹)).val = transvection i j ((v i / v j) * x) := by
  rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
  change ad (σ a) (σ u).val = _
  rw [hu, transvection, ad_add]
  have hone : ad (σ a) 1 = 1 := by
    simpa using ad_scalar (σ a) (1 : F)
  rw [hone, transvection]
  apply congrArg ((1 : Matrix n n F) + ·)
  ext k l
  rw [ad_diag ha, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · exact mul_zero _

theorem root_off (inj : Function.Injective σ) (t : Torus σ) (hf : Crossed σ f)
    (hn : Normalized σ f) (hij : i ≠ j) (hu : (σ u).val = transvection i j x)
    (k l : n) (hkl : k ≠ l) (h₁ : ¬(i = k ∧ j = l)) (h₂ : ¬(j = k ∧ i = l)) :
    f u k l = 0 := by
  obtain ⟨a, v, ha, hr, hs⟩ := t.masks i j hij k l hkl h₁ h₂
  have he := (root_covariance inj hf hn hij ha hu hu (by rw [hr, one_mul])).off hkl
  rw [Matrix.add_apply, ad_diag ha, Matrix.single_apply_of_ne _ _ _ _ _ h₁, add_zero] at he
  apply (mul_eq_zero.mp (show (v k / v l - 1) * f u k l = 0 by
    rw [sub_mul, one_mul, ← he, sub_self])).resolve_left
  exact sub_ne_zero.mpr hs

theorem root_reverse_constraint (inj : Function.Injective σ) (hf : Crossed σ f)
    (hn : Normalized σ f) (hij : i ≠ j) (hu : (σ u).val = transvection i j x)
    (hx : x ≠ 0) {l : F} (hr : Ratio σ i j l) (hl : l ≠ 1) :
    l * (f u j j - f u i i) - x*(1+l+l^2)*f u j i = 0 := by
  obtain ⟨a, v, ha, rfl⟩ := hr
  let b := a*u*a⁻¹
  let z := v i / v j
  have hz : z ≠ 0 := div_ne_zero (diag_ne ha i) (diag_ne ha j)
  have hb : (σ b).val = transvection i j (z*x) := scale_root ha hu
  have he := root_covariance inj hf hn hij ha hu hb rfl
  have hd := he.diff j i
  simp only [Matrix.add_apply, ad_diag ha, div_self (diag_ne ha j), div_self (diag_ne ha i),
    one_mul, Matrix.single_apply_of_ne i j _ j j (by simp [hij]),
    Matrix.single_apply_of_ne i j _ i i (by simp [hij.symm]), add_zero] at hd
  have hr := he.off hij.symm
  rw [Matrix.add_apply, ad_diag ha, Matrix.single_apply_of_ne _ _ _ _ _ (by simp [hij]),
    add_zero, ← inv_div] at hr
  change _ = z⁻¹ * f u j i at hr
  have eqn := (hf.commute (roots_commute inj hij hu hb)).off hij
  rw [ad_root_ij hij hu, ad_root_ij hij hb, hd, hr] at eqn
  apply mul_left_cancel₀ (mul_ne_zero hx (sub_ne_zero.mpr hl))
  rw [mul_zero]
  change x * (z-1) * (z * (f u j j - f u i i) - x*(1+z+z^2)*f u j i) = 0
  linear_combination -z * eqn - x^2 * f u j i * (mul_inv_cancel₀ hz)

theorem root_reverse (inj : Function.Injective σ) (t : Torus σ) (hf : Crossed σ f)
    (hn : Normalized σ f) (hij : i ≠ j) (hu : (σ u).val = transvection i j x) :
    f u j i = 0 ∧ f u i i = f u j j := by
  by_cases hx : x = 0
  · have he : u = 1 := by
      apply inj
      apply Units.ext
      simp only [hu, hx, transvection, Matrix.single_zero, add_zero, map_one, Units.val_one]
    rw [he]
    exact ⟨hf.one.off hij.symm, sub_eq_zero.mp (by simpa using hf.one.diff i j)⟩
  obtain ⟨l, hr, h0, h1, h2, h3⟩ := t.scales i j hij
  have ha := root_reverse_constraint inj hf hn hij hu hx hr h1
  have hb := root_reverse_constraint inj hf hn hij hu hx hr.sq h2
  have hq : (l-1)*(l^3-1)*x*f u j i = 0 := by linear_combination l * ha - hb
  have hz := (mul_eq_zero.mp hq).resolve_left
    (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h3)) hx)
  rw [hz, mul_zero, sub_zero] at ha
  exact ⟨hz, (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left h0)).symm⟩

theorem root_fixed (inj : Function.Injective σ) (t : Torus σ) (hf : Crossed σ f)
    (hn : Normalized σ f) (hij : i ≠ j) (hu : (σ u).val = transvection i j x)
    (hb : (σ b).val = transvection i j y) : ad (σ b) (f u) = f u := by
  obtain ⟨hrev, hdiag⟩ := root_reverse inj t hf hn hij hu
  apply root_commute_of_entries hb _ _ hdiag
  · intro l hl
    by_cases he : l = i
    · exact he ▸ hrev
    exact root_off inj t hf hn hij hu _ _ hl.symm (by simp [hij]) (by simp [Ne.symm he])
  · intro k hk
    by_cases he : k = j
    · exact he ▸ hrev
    exact root_off inj t hf hn hij hu _ _ hk (by simp [hij.symm]) (by simp [Ne.symm he])

/-- Rational invariant classes vanish as soon as there is a separating
diagonal element for each off-diagonal entry and a nontrivial root per pair. -/
theorem no_fixed_class (sep : Separates σ)
    (roots : ∀ i j : n, i ≠ j → ∃ u : G, ∃ x : F, (σ u).val = transvection i j x ∧ x ≠ 0)
    (X : Matrix n n F) (hX : ∀ g : G, Congr (ad (σ g) X) X) : Congr X 0 := by
  have hd : OnDiag X := by
    intro i j hij
    obtain ⟨a, v, ha, hne⟩ := sep i j hij
    have he := (hX a).off hij
    rw [ad_diag ha] at he
    exact (mul_eq_zero.mp (show (v i / v j - 1)*X i j = 0 by
      rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hne)
  apply Congr.zero_of_entries X hd
  intro i j
  by_cases hij : i = j
  · exact hij ▸ rfl
  obtain ⟨u, x, hu, hx⟩ := roots i j hij
  have he := ((hX u).sub (Congr.refl X)).off hij
  rw [ad_root_diag hij hu hd, Matrix.single_apply_same, sub_self, Matrix.zero_apply] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hx)).symm

end NewProof.Diagonal
