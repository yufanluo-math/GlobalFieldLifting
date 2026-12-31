module

public import NewProof.MovingSingle
public import Mathlib.Data.Fintype.Sum

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The old prime (when present) and the earlier solutions form
one family. The pairing against that family is computed before
calling exactness. -/
noncomputable section
namespace NewProof.Moving
open Finset
variable {G P B Γ E I : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {m p : ℕ} {χ : Γ →* (ZMod m)ˣ}
  [DecidableEq P] {S : Finset P} [Fintype I]
local notation "A" => ZMod m
local notation "U" => Row Γ A

variable {O : Type} [Fintype O] {F : G →* E} 
  {Q : O → B} {φ Δ : G}
variable [DecidableEq Γ]
local notation "C" => Single X σ m S F Q φ Δ


def tags (c : I → C) : O ⊕ I → B := Sum.elim Q (fun i => (c i).r)
def tagφ (χ : Γ →* Aˣ) (x : I → U) : O ⊕ I → U :=
  Sum.elim (fun _ => 0) (fun i => dagger χ (x i))
def tagτ (O I Γ : Type) [Group Γ] [DecidableEq Γ] (m : ℕ) : O ⊕ I → Row Γ (ZMod m) :=
  Sum.elim (fun _ => -atom 1) (fun _ => 0)

variable (c : I → Single X σ m S F Q φ Δ)

omit [Fintype I] in
theorem tags_distinct (init : Origin X σ m p S F Q φ Δ)
    (dist : X.Distinct (fun i => (c i).r)) : X.Distinct (tags c) := by
  intro i j eq
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (init.apart eq)
    | inr j => exact False.elim ((c j).away i eq.symm)
  | inr i =>
    cases j with
    | inl j => exact False.elim ((c i).away j eq)
    | inr j => exact congrArg Sum.inr (dist eq)

omit [Fintype I] in
theorem tags_avoid (init : Origin X σ m p S F Q φ Δ) : X.Avoids (tags c) S := by
  rintro (o|i)
  · exact init.outside o
  · exact (c i).out

omit [Fintype I] in
theorem tags_split (init : Origin X σ m p S F Q φ Δ) :
    ∀ i, X.Split σ.ker (tags c i) := by
  rintro (o|i)
  · exact init.split o
  · exact (c i).split

theorem tags_subset : base X S Q ⊆ base X S (tags c) := by
  intro a h
  rcases (mem_base a).mp h with h | ⟨o,h⟩
  · exact mem_union_left _ h
  · exact (mem_base _).mpr (.inr ⟨.inl o,h⟩)

omit [Fintype I] in
theorem tags_mixed (init : Origin X σ m p S F Q φ Δ) :
    ∀ i, m = p ∨ tagτ O I Γ m i = 0 := by
  rintro (o|i)
  · exact .inl (init.first o)
  · exact .inr rfl

theorem tags_pair (init : Origin X σ m p S F Q φ Δ)
    (x : I → U) (ψ : G → Covectors Γ A) (h : DualCrossed σ χ ψ) :
    (∑ i, (ψ (X.τ (tags c i)) (tagφ χ x i) - ψ (X.φ (tags c i)) (tagτ O I Γ m i))) =
      ψ φ (atom 1) + ∑ i, ψ (X.τ (c i).r) (dagger χ (x i)) := by
  rw [init.eval _ ψ h.onKernel,LinearMap.sum_apply,Fintype.sum_sum_type]
  simp [tags,tagφ,tagτ]

theorem tags_unram (ram : InertiaFacts X p S) (k : ℕ) (hm : m = p ^ k)
    {d : G → U} (hd : Crossed σ d) (r : B)
    (hu : Unram X (insert (X.prime r) (base X S (tags c))) d)
    (hτ : ∀ i, d (X.τ (c i).r) = 0) :
    Unram X (insert (X.prime r) (base X S Q)) d := by
  intro t ht
  by_cases h : X.prime t ∈ insert (X.prime r) (base X S (tags c))
  · rcases mem_insert.mp h with eq | e
    · exact False.elim (ht (mem_insert.mpr (.inl eq)))
    rcases (mem_base _).mp e with hs | ⟨o|i,eq⟩
    · exact False.elim (ht (mem_insert_of_mem (mem_union_left _ hs)))
    · exact False.elim (ht (mem_insert_of_mem ((mem_base _).mpr (.inr ⟨o,eq⟩))))
    · exact ram.kill (c i).out (c i).split hd k hm (hτ i) t eq.symm
  · exact hu t h

#print axioms tags_pair
#print axioms tags_unram
end NewProof.Moving
end
