module

public import NewProof.BlocksDegree
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Uniform degree bounds pass from individual coordinates to cochains.
No bound on the size of the set of local primes, or even finiteness
of the indexing group, is needed. -/
noncomputable section
namespace NewProof.Blocks
open Finset
variable {I J V W Z : Type*} {a b d : ℕ}


theorem Low.pi [Finite I] [AddCommMonoid V] [Finite V]
    (F : Finset I → J → V) (h : ∀ i, Low d (fun x => F x i)) : Low d F := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite V
  let R := Set.range (fun j x => F x j)
  let := Fintype.ofFinite R
  let f : J → R := fun j => ⟨fun x => F x j,j,rfl⟩
  let L : R → V → J → V := fun w v j => if w = f j then v else 0
  have add (w : R) (v v' : V) : L w (v+v') = L w v + L w v' := by
    funext j
    by_cases e : w = f j <;> simp [L,e]
  have one (w : R) : Low d w.val := by
    obtain ⟨j,hj⟩ := w.property
    rw [← hj]
    exact h j
  have eq : F = fun x => ∑ w : R, L w (w.val x) := by
    funext x j
    simp [Finset.sum_apply,L,f]
  rw [eq]
  exact Low.sum univ (fun w x => L w (w.val x)) (fun w _ => (one w).map _ (add w))

theorem Low.pair [AddCommMonoid V] [AddCommMonoid W]
    {f : Finset I → V} {g : Finset I → W} (hf : Low d f) (hg : Low d g) :
    Low d (fun x => (f x,g x)) := by
  have h := hf.map (fun v => (v,(0:W))) (by intros; simp)
  have k := hg.map (fun w => ((0:V),w)) (by intros; simp)
  have eq : (fun x => (f x,g x)) = (fun x => (f x,(0:W)) + ((0:V),g x)) := by
    ext <;> simp
  rw [eq]
  exact h.add k

#print axioms Low.pi
#print axioms Low.pair
end NewProof.Blocks
end
