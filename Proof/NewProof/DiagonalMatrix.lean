module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Cocycles modulo scalars

Use arbitrary matrix representatives. Equality in the quotient means exactly
that the difference is a scalar matrix, so no division by the rank occurs.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix

variable {n R G : Type*} [DecidableEq n] [CommRing R] [Group G]

/-- Equality of representatives in gl / scalar matrices. -/
def Congr (X Y : Matrix n n R) : Prop := ∃ c : R, X = Y + c • (1 : Matrix n n R)

namespace Congr

variable {X Y Z A B : Matrix n n R}

@[refl] theorem refl (X : Matrix n n R) : Congr X X := ⟨0, by simp⟩

@[symm] theorem symm (h : Congr X Y) : Congr Y X := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨-c, by rw [neg_smul]; abel⟩

@[trans] theorem trans (h : Congr X Y) (k : Congr Y Z) : Congr X Z := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨d, rfl⟩ := k
  exact ⟨d+c, by rw [add_smul]; abel⟩

theorem of_eq (h : X = Y) : Congr X Y := h ▸ refl Y

theorem add (h : Congr X Y) (k : Congr A B) : Congr (X + A) (Y + B) := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨d, rfl⟩ := k
  exact ⟨c+d, by rw [add_smul]; abel⟩

theorem sub (h : Congr X Y) (k : Congr A B) : Congr (X - A) (Y - B) := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨d, rfl⟩ := k
  exact ⟨c-d, by rw [sub_smul]; abel⟩

theorem off (h : Congr X Y) {i j : n} (hij : i ≠ j) : X i j = Y i j := by
  obtain ⟨c, rfl⟩ := h
  simp [Matrix.one_apply_ne hij]

theorem diff (h : Congr X Y) (i j : n) : X i i - X j j = Y i i - Y j j := by
  obtain ⟨c, rfl⟩ := h
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq]
  abel

theorem zero_of_entries (X : Matrix n n R) (offDiag : ∀ i j, i ≠ j → X i j = 0)
    (same : ∀ i j, X i i = X j j) : Congr X 0 := by
  classical
  cases isEmpty_or_nonempty n with
  | inl h => exact ⟨0, Matrix.ext fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨k⟩ := h
    refine ⟨X k k, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      simpa using same i k
    · simp [offDiag i j hij, Matrix.one_apply_ne hij]

theorem of_entries (offDiag : ∀ i j, i ≠ j → X i j = Y i j)
    (same : ∀ i j, X i i - X j j = Y i i - Y j j) : Congr X Y := by
  have h := zero_of_entries (X - Y)
    (fun i j hij => sub_eq_zero.mpr (offDiag i j hij))
    (fun i j => by simp only [Matrix.sub_apply]; linear_combination same i j)
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by rw [zero_add] at hc; rw [add_comm]; exact sub_eq_iff_eq_add.mp hc⟩

end Congr

variable [Fintype n]

def ad (a : GL n R) (X : Matrix n n R) : Matrix n n R :=
  a.val * X * a⁻¹.val

theorem ad_mul (a b : GL n R) (X : Matrix n n R) :
    ad (a*b) X = ad a (ad b X) := by
  simp only [ad, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

@[simp] theorem ad_one (X : Matrix n n R) : ad 1 X = X := by simp [ad]

@[simp] theorem ad_zero (a : GL n R) : ad a 0 = 0 := by simp [ad]

theorem ad_add (a : GL n R) (X Y : Matrix n n R) :
    ad a (X + Y) = ad a X + ad a Y := by
  simp only [ad, Matrix.mul_add, Matrix.add_mul]

theorem ad_sub (a : GL n R) (X Y : Matrix n n R) :
    ad a (X - Y) = ad a X - ad a Y := by
  simp only [ad, Matrix.mul_sub, Matrix.sub_mul]

theorem ad_smul (a : GL n R) (c : R) (X : Matrix n n R) :
    ad a (c • X) = c • ad a X := by
  rw [ad, Matrix.mul_smul, Matrix.smul_mul, ad]

theorem ad_scalar (a : GL n R) (c : R) : ad a (c • 1) = c • 1 := by
  rw [ad_smul, ad, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]

theorem Congr.ad_apply {X Y : Matrix n n R} (h : Congr X Y) (a : GL n R) :
    Congr (ad a X) (ad a Y) := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨c, by rw [ad_add, ad_scalar]⟩

def Crossed (σ : G →* GL n R) (f : G → Matrix n n R) : Prop :=
  ∀ x y, Congr (f (x*y)) (f x + ad (σ x) (f y))

def boundary (σ : G →* GL n R) (B : Matrix n n R) (g : G) : Matrix n n R :=
  ad (σ g) B - B

def adjust (σ : G →* GL n R) (f : G → Matrix n n R) (B : Matrix n n R)
    (g : G) : Matrix n n R :=
  f g - boundary σ B g

namespace Crossed

variable {σ : G →* GL n R} {f : G → Matrix n n R}

theorem one (hf : Crossed σ f) : Congr (f 1) 0 := by
  have h := (hf 1 1).sub (Congr.refl (f 1))
  rw [one_mul, map_one, ad_one, sub_self, add_sub_cancel_right] at h
  exact h.symm

theorem adjust_of (hf : Crossed σ f) (B : Matrix n n R) : Crossed σ (adjust σ f B) := by
  intro x y
  apply ((hf x y).sub (Congr.refl (boundary σ B (x*y)))).trans
  apply Congr.of_eq
  simp only [boundary, adjust, map_mul, ad_mul, ad_sub]
  abel

theorem covariance (hf : Crossed σ f) {a x y : G} (h : a*x = y*a) :
    Congr (f y) (ad (σ a) (f x) + (f a - ad (σ y) (f a))) := by
  have hc := ((hf y a).symm.trans ((Congr.of_eq (congrArg f h.symm)).trans (hf a x))).sub
    (Congr.refl (ad (σ y) (f a)))
  rw [add_sub_cancel_right] at hc
  exact hc.trans <| Congr.of_eq (by abel)

theorem commute (hf : Crossed σ f) {a b : G} (h : a*b = b*a) :
    Congr (ad (σ a) (f b) - f b) (ad (σ b) (f a) - f a) := by
  have hc := ((hf a b).symm.trans ((Congr.of_eq (congrArg f h)).trans (hf b a))).sub
    (Congr.refl (f a + f b))
  exact (Congr.of_eq (by abel)).trans (hc.trans (Congr.of_eq (by abel)))

theorem zero_mul (hf : Crossed σ f) {a b : G} (ha : Congr (f a) 0)
    (hb : Congr (f b) 0) : Congr (f (a*b)) 0 := by
  exact (hf a b).trans ((ha.add (hb.ad_apply (σ a))).trans (Congr.of_eq (by simp)))

theorem fixed_of_zero_conjugate (hf : Crossed σ f) {a x y : G} (h : a*x = y*a)
    (hx : Congr (f x) 0) (hy : Congr (f y) 0) :
    Congr (ad (σ y) (f a)) (f a) := by
  have eqn := ((hf y a).symm.trans ((Congr.of_eq (congrArg f h.symm)).trans (hf a x)))
  have hh := (hy.add (Congr.refl _)).symm.trans (eqn.trans
    ((Congr.refl _).add (hx.ad_apply (σ a))))
  simpa using hh

end Crossed

end NewProof.Diagonal
