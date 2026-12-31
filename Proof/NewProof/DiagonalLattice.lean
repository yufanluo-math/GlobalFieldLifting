module

public import NewProof.DiagonalSupport
public import NewProof.DiagonalCommutator
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The root lattice of the principal congruence subgroup

The root parameter x ranges through the integral ring. Its matrix entry is tx.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix

variable {n G R F : Type*} [DecidableEq n] [Fintype n] [Group G] [CommRing R] [Field F]
    {σ : G →* GL n F} {r : R →+* F} {t : R} {f : G → Matrix n n F}
    {a : G} {v : n → F} {i j : n}

structure RootLattice (σ : G →* GL n F) (r : R →+* F) (t : R) where
  inj : Function.Injective σ
  ring_inj : Function.Injective r
  nz : r t ≠ 0
  torus : Torus σ
  u : n → n → R → G
  mat : ∀ i j, i ≠ j → ∀ x, (σ (u i j x)).val = transvection i j (r (t*x))
  squares : ∀ i j, i ≠ j → ∀ z, Ratio σ i j (r ((1+t*z)^2))
  integral : ∀ a : G, ∀ v, (σ a).val = diagonal v → ∀ i j, ∃ s, r s = v i / v j
  common : ∃ d, r d ≠ 0 ∧ ∀ i j, i ≠ j → Ratio σ i j (r (1+d))

namespace RootLattice

variable (M : RootLattice σ r t)

def Slopes (f : G → Matrix n n F) (c : n → n → F) : Prop :=
  ∀ i j, i ≠ j → ∀ x : R, f (M.u i j x) i j = c i j * r (t*x)

def Pure (f : G → Matrix n n F) (c : n → n → F) (d : R) : Prop :=
  ∀ i j, i ≠ j → ∀ x : R,
    Congr (f (M.u i j (d*x))) (single i j (c i j * r (t*(d*x))))

def Marked (f : G → Matrix n n F) : Prop :=
  ∀ i j, i ≠ j → ∃ a : G, ∃ v : n → F,
    (σ a).val = diagonal v ∧ v i / v j = r (1+t) ∧ f a i i = f a j j

def Regular [TopologicalSpace R] [TopologicalSpace F] (f : G → Matrix n n F) : Prop :=
  ∀ i j, i ≠ j → Continuous fun x : R => f (M.u i j x) i j

theorem marked_adjust (hm : Marked (σ := σ) (r := r) (t := t) f) (B : Matrix n n F) :
    Marked (σ := σ) (r := r) (t := t) (adjust σ f B) := by
  intro i j hij
  obtain ⟨a, v, ha, hv, he⟩ := hm i j hij
  exact ⟨a, v, ha, hv, by rw [adjust_on_diag ha, adjust_on_diag ha, he]⟩

theorem regular_adjust [TopologicalSpace R] [TopologicalSpace F] [IsTopologicalRing F]
    (hr : Continuous r) (h : M.Regular f) (B : Matrix n n F) : M.Regular (adjust σ f B) := by
  intro i j hij
  have he : (fun x : R => adjust σ f B (M.u i j x) i j) = fun x =>
      f (M.u i j x) i j - (r t * r x * (B j j - B i i) - (r t * r x)^2 * B j i) := by
    funext x
    rw [adjust, Matrix.sub_apply, boundary, ad_root_ij hij (M.mat i j hij x), map_mul]
  rw [he]
  exact (h i j hij).sub (((continuous_const.mul hr).mul continuous_const).sub
    (((continuous_const.mul hr).pow 2).mul continuous_const))

theorem root_add (hf : Crossed σ f) (hn : Normalized σ f) (hij : i ≠ j) (x y : R) :
    Congr (f (M.u i j (x+y))) (f (M.u i j x) + f (M.u i j y)) := by
  have hxy := M.mat i j hij (x+y)
  rw [mul_add, map_add] at hxy
  have he := hf (M.u i j x) (M.u i j y)
  rw [root_product M.inj hij (M.mat i j hij x) (M.mat i j hij y) hxy,
    root_fixed M.inj M.torus hf hn hij (M.mat i j hij y) (M.mat i j hij x)] at he
  exact he

theorem root_zero (hij : i ≠ j) : M.u i j 0 = 1 := by
  apply M.inj
  apply Units.ext
  simp [M.mat i j hij, transvection]

def coefficient (hf : Crossed σ f) (hn : Normalized σ f) (hij : i ≠ j) : R →+ F where
  toFun x := f (M.u i j x) i j
  map_zero' := by rw [M.root_zero hij]; exact hf.one.off hij
  map_add' x y := (M.root_add hf hn hij x y).off hij

theorem coeff_covariance (hf : Crossed σ f) (hn : Normalized σ f) (hij : i ≠ j)
    (ha : (σ a).val = diagonal v) {s : R} (hs : v i / v j = r s) (x : R) :
    M.coefficient hf hn hij (s*x) =
    r s * M.coefficient hf hn hij x + r (t*(s*x)) * (f a i i - f a j j) := by
  have he := (root_covariance M.inj hf hn hij ha (M.mat i j hij x)
    (M.mat i j hij (s*x)) (by rw [hs]; simp only [map_mul]; ring)).off hij
  rw [Matrix.add_apply, ad_diag ha, Matrix.single_apply_same, hs] at he
  exact he

theorem coeff_square (hf : Crossed σ f) (hn : Normalized σ f) (hij : i ≠ j) :
    SquareLaw r t (M.coefficient hf hn hij) := by
  intro z
  obtain ⟨a, v, ha, hv⟩ := M.squares i j hij z
  refine ⟨r (t*(1+t*z)^2) * (f a i i - f a j j), fun x => ?_⟩
  rw [M.coeff_covariance hf hn hij ha hv x]
  simp only [map_mul]
  ring

theorem coeff_marked (hf : Crossed σ f) (hn : Normalized σ f) (hij : i ≠ j)
    (hm : Marked (σ := σ) (r := r) (t := t) f) (x : R) :
    M.coefficient hf hn hij (t*x) = r t * M.coefficient hf hn hij x := by
  obtain ⟨a, v, ha, hv, he⟩ := hm i j hij
  have h := M.coeff_covariance hf hn hij ha hv x
  rw [add_mul, one_mul, map_add, map_add, map_one r, he, sub_self, mul_zero, add_zero] at h
  linear_combination h

theorem slopes_of_linear (hf : Crossed σ f) (hn : Normalized σ f)
    (h : ∀ (i j : n) (hij : i ≠ j) (x : R),
      M.coefficient hf hn hij x = r x * M.coefficient hf hn hij 1) : ∃ c, M.Slopes f c := by
  refine ⟨fun i j => f (M.u i j 1) i j / r t, fun i j hij x => ?_⟩
  change M.coefficient hf hn hij x = (M.coefficient hf hn hij 1 / r t) * r (t*x)
  rw [h i j hij x, map_mul]
  field_simp [M.nz]

theorem torus_zero (hf : Crossed σ f) (hn : Normalized σ f)
    {c : n → n → F} (hc : M.Slopes f c) (ha : (σ a).val = diagonal v) : Congr (f a) 0 := by
  apply Congr.zero_of_entries _ (hn a v ha)
  intro i j
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨s, hs⟩ := M.integral a v ha i j
  have hne : r s ≠ 0 := by rw [hs]; exact div_ne_zero (diag_ne ha i) (diag_ne ha j)
  have he := M.coeff_covariance hf hn hij ha hs.symm 1
  change f (M.u i j (s*1)) i j =
    r s * f (M.u i j 1) i j + r (t*(s*1)) * (f a i i - f a j j) at he
  rw [hc i j hij, hc i j hij, mul_one, mul_one, map_mul] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show r t * r s * (f a i i - f a j j) = 0 by linear_combination -he)).resolve_left
      (mul_ne_zero M.nz hne))

theorem pure_deep (hf : Crossed σ f) (hn : Normalized σ f)
    {c : n → n → F} (hc : M.Slopes f c) : ∃ d, r d ≠ 0 ∧ M.Pure f c d := by
  obtain ⟨d, hd, hs⟩ := M.common
  refine ⟨d, hd, fun i j hij x => ?_⟩
  have hu := M.mat i j hij (d*x)
  apply Congr.of_entries
  · intro k l hkl
    by_cases he : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := he
      rw [hc i j hij, Matrix.single_apply_same]
    rw [Matrix.single_apply_of_ne _ _ _ _ _ he]
    by_cases he' : j = k ∧ i = l
    · obtain ⟨rfl, rfl⟩ := he'
      exact (root_reverse M.inj M.torus hf hn hij hu).1
    exact root_off M.inj M.torus hf hn hij hu _ _ hkl he he'
  · intro k l
    obtain ⟨a, v, ha, hv⟩ := hs i j hij
    have eqn := root_covariance M.inj hf hn hij ha (M.mat i j hij x)
      (M.mat i j hij ((1+d)*x)) (by rw [hv]; simp only [map_mul]; ring)
    rw [add_mul, one_mul] at eqn
    have he := ((M.root_add hf hn hij x (d*x)).symm.trans eqn).diff k l
    have hz (q : n) (b : F) : single i j b q q = 0 :=
      Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hij (h.1.trans h.2.symm))
    simp only [Matrix.add_apply, ad_diag ha, div_self (diag_ne ha k), div_self (diag_ne ha l),
      one_mul, hz, add_zero] at he
    rw [hz, hz]
    linear_combination he

end RootLattice

end NewProof.Diagonal
