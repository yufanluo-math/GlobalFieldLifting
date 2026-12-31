module

public import NewProof.MovingSelection
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Abel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Cyclic cancellation with p + 1 auxiliary primes, including p = 2. -/
noncomputable section
namespace NewProof.Moving
open Finset
variable {C P U A : Type*} [AddCommGroup U]
  {site : C → P} {cross : C → C → U} {p : ℕ}

local notation "Idx" => ZMod (p+1)

/-- The two directed edge contributions are written additively. -/
def edges (τ : U →+ U) (w : U) (i j : Idx) : U :=
  (if i = j-1 then -w else 0) + (if i = j+1 then -τ w else 0)

theorem edges_symm (τ : U →+ U) (inv : Function.Involutive τ) (w : U) (i j : Idx) :
    edges τ w i j = τ (edges τ w j i) := by
  unfold edges
  rw [map_add, apply_ite τ, apply_ite τ, map_zero, map_neg, map_neg, inv, add_comm]
  simp only [eq_sub_iff_add_eq, eq_comm]

theorem edges_diag (hp : 2 ≤ p) (τ : U →+ U) (w : U) (i : Idx) : edges τ w i i = 0 := by
  let : Fact (1 < p+1) := ⟨by omega⟩
  have ns : i ≠ i - 1 := by
    intro eq
    have : (1 : Idx) = 0 := add_left_cancel ((eq_sub_iff_add_eq.mp eq).trans (add_zero i).symm)
    exact one_ne_zero this
  have np : i ≠ i + 1 := by
    intro eq
    have : (0 : Idx) = 1 := add_left_cancel ((add_zero i).trans eq)
    exact zero_ne_one this
  simp [edges,ns,np]

theorem sum_edges (τ : U →+ U) (w : U) (j : Idx) :
    ∑ i : Idx, edges τ w i j = -w + -τ w := by
  simp [edges,Finset.sum_add_distrib]

/-- The choice of the cycle depends on the common diagonal. In particular
one cannot fix the off-diagonal values before minimizing. -/
theorem cycle [Finite U] [SMul A U] (hp : 2 ≤ p)
    (τ : U →+ U) (inv : Function.Involutive τ) (extend : CanExtend site cross τ)
    (e : U) (norm : ∀ c, ∃ w : U, ∃ b : A, cross c c = w + τ w + b • e)
    (avoid : Finset P) :
    ∃ (f : Idx → C) (b : A), Function.Injective (site ∘ f) ∧ (∀ i, site (f i) ∉ avoid) ∧
       ∀ j, ∑ i : Idx, cross (f i) (f j) = b • e := by
  obtain ⟨B,⟨c,hc⟩,choose⟩ := select_matrix (J := Idx) site cross τ extend
  obtain ⟨w,b,hb⟩ := norm c
  have eqB : B = w + τ w + b • e := hc.symm.trans hb
  obtain ⟨f,hi,hd,hx⟩ := choose avoid (edges τ w)
    (fun i j _ => edges_symm τ inv w i j) univ
  refine ⟨f,b,fun _ _ h => hi (mem_univ _) (mem_univ _) h,fun i => (hd i (mem_univ i)).1,?_⟩
  intro j
  have eq (i : Idx) : cross (f i) (f j) = (if i = j then B else 0) + edges τ w i j := by
    by_cases h : i = j
    · subst i
      rw [if_pos rfl,edges_diag hp,add_zero]
      exact (hd j (mem_univ j)).2
    · rw [if_neg h, zero_add]
      exact hx i (mem_univ i) j (mem_univ j) h
  simp_rw [eq]
  rw [Finset.sum_add_distrib, sum_edges, Finset.sum_ite_eq', if_pos (mem_univ j), eqB]
  abel

theorem old_inertia (p : ℕ) (v : U) (killed : p • v = 0) :
    ∑ _ : ZMod (p+1), -v = -v := by
  rw [sum_const,card_univ,ZMod.card,add_smul,one_smul,smul_neg,killed,neg_zero,zero_add]

theorem new_inertia {J : Type*} [Fintype J] [DecidableEq J] (i : J) (v : U)
    (eval : J → U) (diag : eval i = v) (off : ∀ j, j ≠ i → eval j = 0) :
    ∑ j, eval j = v := by
  rw [Finset.sum_eq_single i (fun j _ h => off j h) (by simp),diag]

#print axioms cycle
#print axioms old_inertia
#print axioms new_inertia
end NewProof.Moving
end
