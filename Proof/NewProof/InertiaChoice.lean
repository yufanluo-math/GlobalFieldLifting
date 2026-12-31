module

public import NewProof.Chebotarev
public import Mathlib.Data.Fintype.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Simultaneous distinct choices with arbitrary finite exclusions. -/
namespace NewProof.Inertia
open Finset
variable {I G P B : Type} [Fintype I] [Group G] {X : Sites G P B}

theorem choose_distinct (X : Sites G P B) [Nonempty B] (good : I → B → Prop)
    (chooseOne : ∀ i, ∀ avoid : Finset P, ∃ b, X.prime b ∉ avoid ∧ good i b)
    (avoid : Finset P) : ∃ f : I → B, X.Distinct f ∧ X.Avoids f avoid ∧ ∀ i, good i (f i) := by
  classical
  have aux (s : Finset I) :
      ∃ f : I → B, Set.InjOn (X.prime ∘ f) ↑s ∧
        ∀ i ∈ s, X.prime (f i) ∉ avoid ∧ good i (f i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary B,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,dist,h⟩ := ih
      obtain ⟨b,hb,gb⟩ := chooseOne i (avoid ∪ s.image (X.prime ∘ f))
      have ne (j) (hj : j ∈ s) : X.prime b ≠ X.prime (f j) := by
        intro e
        exact hb (mem_union_right _ (mem_image.mpr ⟨j,hj,e.symm⟩))
      have neq (j) (hj : j ∈ s) : j ≠ i := fun e => hi (e ▸ hj)
      refine ⟨Function.update f i b,?_,?_⟩
      · intro a ha d hd eq
        change X.prime (Function.update f i b a) = X.prime (Function.update f i b d) at eq
        rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hd with rfl|hd'
        · rfl
        · rw [Function.update_self,Function.update_of_ne (neq d hd')] at eq
          exact False.elim (ne d hd' eq)
        · rw [Function.update_self,Function.update_of_ne (neq a ha')] at eq
          exact False.elim (ne a ha' eq.symm)
        · rw [Function.update_of_ne (neq a ha'),Function.update_of_ne (neq d hd')] at eq
          exact dist ha' hd' eq
      · intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · rw [Function.update_self]
          exact ⟨fun e => hb (mem_union_left _ e),gb⟩
        · rw [Function.update_of_ne (neq j hj)]
          exact h j hj
  obtain ⟨f,d,h⟩ := aux univ
  exact ⟨f,fun _ _ e => d (mem_univ _) (mem_univ _) e,
    fun i => (h i (mem_univ _)).1,fun i => (h i (mem_univ _)).2⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem read_many (cheb : Chebotarev X) {Z : Type*} {f : G → Z} (lc : IsLocallyConstant f)
    (y : I → G) (avoid : Finset P) :
    ∃ q : I → B, X.Distinct q ∧ X.Avoids q avoid ∧ ∀ i, f (X.φ (q i)) = f (y i) := by
  obtain ⟨b,_⟩ := cheb.read lc 1 avoid
  let : Nonempty B := ⟨b⟩
  exact choose_distinct X (fun i b => f (X.φ b) = f (y i))
    (fun i w => cheb.read lc (y i) w) avoid

#print axioms read_many
end NewProof.Inertia
