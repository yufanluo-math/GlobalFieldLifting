module

public import NewProof.DiagonalMatrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Diagonal normalization and conjugation of a transvection
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix

variable {n G F : Type*} [DecidableEq n] [Group G] [Field F]

def OnDiag (X : Matrix n n F) : Prop := ∀ i j, i ≠ j → X i j = 0

theorem OnDiag.eq {X : Matrix n n F} (h : OnDiag X) :
    X = diagonal (fun i => X i i) := by
  ext i j
  by_cases hij : i = j
  · subst j; simp
  · rw [h i j hij, Matrix.diagonal_apply_ne _ hij]

variable [Fintype n] {σ : G →* GL n F} {f : G → Matrix n n F}
    {a b u : G} {v w : n → F} {x : F} {i j : n}

def Normalized (σ : G →* GL n F) (f : G → Matrix n n F) : Prop :=
  ∀ a : G, ∀ v : n → F, (σ a).val = diagonal v → OnDiag (f a)

def Separates (σ : G →* GL n F) : Prop :=
  ∀ i j : n, i ≠ j → ∃ a : G, ∃ v : n → F, (σ a).val = diagonal v ∧ v i / v j ≠ 1

theorem diag_ne {A : GL n F} (h : A.val = diagonal v) (k : n) : v k ≠ 0 := by
  have hi := congrArg (fun Y : Matrix n n F => Y k k) A.val_inv
  simp only [h, diagonal_mul, one_apply_eq] at hi
  exact left_ne_zero_of_mul_eq_one hi

theorem ad_diag {A : GL n F} (h : A.val = diagonal v) (X : Matrix n n F) (k l : n) :
    ad A X k l = (v k / v l) * X k l := by
  have ha : ad A X * A.val = A.val * X := by
    rw [ad, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
  have he := congrArg (fun Y : Matrix n n F => Y k l) ha
  simp only [h, mul_diagonal, diagonal_mul] at he
  rw [div_mul_eq_mul_div, eq_div_iff (diag_ne h l)]
  exact he

theorem diag_commute (inj : Function.Injective σ)
    (ha : (σ a).val = diagonal v) (hb : (σ b).val = diagonal w) : a*b = b*a := by
  apply inj
  apply Units.ext
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ha, hb,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun k => mul_comm (v k) (w k))

theorem adjust_on_diag (ha : (σ a).val = diagonal v) (B : Matrix n n F) (k : n) :
    adjust σ f B a k k = f a k k := by
  simp [adjust, boundary, ad_diag ha, div_self (diag_ne ha k)]

/-- Normalize each matrix coordinate using a separating element. This avoids
having to find a single regular element in the torus. -/
theorem normalize (inj : Function.Injective σ) (sep : Separates σ) (hf : Crossed σ f) :
    ∃ B, Normalized σ (adjust σ f B) := by
  classical
  have each (i j : n) : ∃ z : F, ∀ (b : G) (w : n → F),
      (σ b).val = diagonal w → i ≠ j → f b i j = (w i / w j - 1) * z := by
    by_cases hij : i = j
    · exact ⟨0, fun _ _ _ h => (h hij).elim⟩
    obtain ⟨a, v, ha, hne⟩ := sep i j hij
    refine ⟨f a i j / (v i / v j - 1), fun b w hb _ => ?_⟩
    have he := (hf.commute (diag_commute inj ha hb)).off hij
    rw [Matrix.sub_apply, Matrix.sub_apply, ad_diag ha, ad_diag hb] at he
    rw [← mul_div_assoc, eq_div_iff (sub_ne_zero.mpr hne)]
    linear_combination he
  choose B hB using each
  refine ⟨Matrix.of B, fun b w hb i j hij => ?_⟩
  simp only [adjust, boundary, Matrix.sub_apply, Matrix.of_apply, ad_diag hb, hB i j b w hb hij]
  ring

theorem ad_eq_of_comm {A : GL n F} {X : Matrix n n F}
    (h : A.val * X = X * A.val) : ad A X = X := by
  rw [ad, h, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

theorem root_inv {A : GL n F} (hij : i ≠ j) (hu : A.val = transvection i j x) :
    A⁻¹.val = transvection i j (-x) := by
  have h : A.val * transvection i j (-x) = 1 := by
    rw [hu, transvection_mul_transvection_same i j hij]
    simp [transvection]
  calc
    A⁻¹.val = A⁻¹.val * 1 := (Matrix.mul_one _).symm
    _ = _ := by rw [← h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem ad_root_ij {A : GL n F} (hij : i ≠ j)
    (hu : A.val = transvection i j x) (X : Matrix n n F) :
    (ad A X - X) i j = x * (X j j - X i i) - x^2 * X j i := by
  rw [ad, hu, root_inv hij hu]
  simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.sub_apply, Matrix.add_apply, Matrix.mul_single_apply_same, Matrix.single_mul_apply_same]
  ring

theorem ad_root_diag {A : GL n F} (hij : i ≠ j)
    (hu : A.val = transvection i j x) {X : Matrix n n F} (hx : OnDiag X) :
    ad A X - X = single i j (x * (X j j - X i i)) := by
  apply Matrix.ext
  intro k l
  by_cases h : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := h
    rw [ad_root_ij hij hu, hx j i hij.symm, mul_zero, sub_zero, Matrix.single_apply_same]
  rw [Matrix.single_apply_of_ne i j _ k l h, ad, hu, root_inv hij hu]
  simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.sub_apply, Matrix.add_apply]
  by_cases hk : k = i
  · subst k
    have hl : l ≠ j := fun he => h ⟨rfl, he.symm⟩
    simp only [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl,
      Matrix.single_mul_apply_same, hx j l hl.symm, mul_zero]
    abel
  · simp only [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk]
    by_cases hl : l = j
    · subst l
      simp only [Matrix.mul_single_apply_same, hx k i hk, zero_mul,
        Matrix.single_mul_apply_of_ne _ _ _ _ _ hk]
      abel
    · simp only [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl]
      abel

theorem root_commute_of_entries {A : GL n F} (hu : A.val = transvection i j x)
    {X : Matrix n n F} (hrow : ∀ l, l ≠ j → X j l = 0) (hcol : ∀ k, k ≠ i → X k i = 0)
    (hdiag : X i i = X j j) : ad A X = X := by
  apply ad_eq_of_comm
  rw [hu, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
  apply congrArg (X + ·)
  ext k l
  by_cases hk : k = i
  · subst k
    rw [Matrix.single_mul_apply_same]
    by_cases hl : l = j
    · subst l; rw [Matrix.mul_single_apply_same, hdiag, mul_comm]
    · rw [hrow l hl, mul_zero, Matrix.mul_single_apply_of_ne _ _ _ _ _ hl]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hk]
    by_cases hl : l = j
    · subst l; rw [Matrix.mul_single_apply_same, hcol k hk, zero_mul]
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl]

theorem diag_cross_root (inj : Function.Injective σ)
    (ha : (σ a).val = diagonal v) (hu : (σ u).val = transvection i j x)
    {y : F} (hb : (σ b).val = transvection i j y) (hy : y = (v i / v j) * x) :
    a*u = b*a := by
  apply inj
  apply Units.ext
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ha, hu, hb,
    transvection, transvection, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul]
  apply congrArg (diagonal v + ·)
  ext k l
  rw [diagonal_mul, mul_diagonal, Matrix.single_apply, Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [hy]
    field_simp [diag_ne ha j]
  · simp

theorem root_covariance (inj : Function.Injective σ) (hf : Crossed σ f) (hn : Normalized σ f)
    (hij : i ≠ j) (ha : (σ a).val = diagonal v) (hu : (σ u).val = transvection i j x)
    {y : F} (hb : (σ b).val = transvection i j y) (hy : y = (v i / v j) * x) :
    Congr (f b) (ad (σ a) (f u) + single i j (y * (f a i i - f a j j))) := by
  have h := hf.covariance (diag_cross_root inj ha hu hb hy)
  rw [← neg_sub (ad (σ b) (f a)), ad_root_diag hij hb (hn a v ha), Matrix.single_neg,
    ← mul_neg, neg_sub] at h
  exact h

end NewProof.Diagonal
