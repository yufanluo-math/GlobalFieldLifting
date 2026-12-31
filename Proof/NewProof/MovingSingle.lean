module

public import NewProof.MovingPrescription
public import NewProof.MovingPT
public import NewProof.TameInertia

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! One datum for both applications. In the first, O is a singleton and
the base element is a Frobenius lift. In the second O is empty and
both group elements are the identity. -/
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

def base (X : Sites G P B) (S : Finset P) (Q : O → B) : Finset P :=
  S ∪ univ.image (X.prime ∘ Q)

omit [TopologicalSpace G] in
theorem mem_base (a : P) : a ∈ base X S Q ↔ a ∈ S ∨ ∃ o, X.prime (Q o) = a := by
  simp [base]

structure Origin (X : Sites G P B) (σ : G →* Γ) (m p : ℕ)
    (S : Finset P) (F : G →* E) (Q : O → B) (φ Δ : G) : Prop where
  apart : X.Distinct Q
  outside : X.Avoids Q S
  split : ∀ o, X.Split σ.ker (Q o)
  first : ∀ _ : O, m = p
  finite : X.Supported (base X S Q) F
  cont : IsLocallyConstant (F : G → E)
  ker : σ φ = 1
  eval : ∀ (W : Type) [AddCommGroup W] (f : G → W), OnKernel σ f →
    f φ = ∑ o, f (X.φ (Q o))
  comm : Δ ∈ ⁅σ.ker, σ.ker⁆

structure Single [DecidableEq Γ] (X : Sites G P B) (σ : G →* Γ) (m : ℕ)
    (S : Finset P) (F : G →* E) (Q : O → B) (φ Δ : G) where
  r : B
  d : G → Row Γ (ZMod m)
  fresh : X.prime r ∉ base X S Q
  split : X.Split σ.ker r
  readF : F (X.φ r) = F (φ*Δ)
  coc : Crossed σ d
  loc : LocallyTrivial X σ S d
  un : Unram X (insert (X.prime r) (base X S Q)) d
  newτ : d (X.τ r) = atom 1
  oldφ : ∀ o, d (X.φ (Q o)) = 0
  oldτ : ∀ o, d (X.τ (Q o)) = -atom 1
  line : ∀ o, ∀ g ∈ X.decomp (Q o), ∃ a : ZMod m, d g = a • atom 1

namespace Single
variable [DecidableEq Γ] (c : Single X σ m S F Q φ Δ)

def site := X.prime c.r
def cross (j : Single X σ m S F Q φ Δ) := c.d (X.φ j.r)

theorem out : X.prime c.r ∉ S := fun h => c.fresh (mem_union_left _ h)

theorem away (o : O) : X.prime c.r ≠ X.prime (Q o) := by
  intro e
  exact c.fresh ((mem_base _).mpr (.inr ⟨o,e.symm⟩))

theorem off {j : Single X σ m S F Q φ Δ} (h : c.site ≠ j.site) :
    c.d (X.τ j.r) = 0 := by
  apply c.un j.r _ _ (X.τmem j.r)
  exact fun he => (mem_insert.mp he).elim (fun e => h e.symm) j.fresh

theorem at_base (init : Origin X σ m p S F Q φ Δ) : c.d φ = 0 := by
  rw [init.eval _ c.d c.coc.onKernel]
  exact sum_eq_zero (fun i _ => c.oldφ i)
end Single

theorem Single.norm [Fintype Γ] [LinearOrder Γ] [NeZero m]
    (c : Single X σ m S F Q φ Δ)
    (ar : Arithmetic X σ χ p S) (init : Origin X σ m p S F Q φ Δ)
    (k : ℕ) (hm : m = p ^ k) :
    ∃ C : U, ∃ b : A, c.cross c = C + dagger χ C + b • atom 1 := by
  obtain ⟨q,hq,tame⟩ := ar.tame _ c.out c.split
  apply norm_of_reciprocity ar.cover ar.brauer ar.cont c.coc c.r c.split c.newτ k hm q hq tame
  intro t ht
  by_cases hs : X.prime t ∈ S
  · exact ⟨t,rfl,.inl (c.loc t hs)⟩
  by_cases h : X.prime t ∈ base X S Q
  · obtain ⟨o,ho⟩ := ((mem_base _).mp h).resolve_left hs
    exact ⟨Q o,ho,.inr (.inl ⟨init.split o,c.line o⟩)⟩
  · exact ⟨t,rfl,.inr (.inr ⟨hs,ar.support t hs,c.un t
      (fun he => (mem_insert.mp he).elim ht h)⟩)⟩

#print axioms Single.norm
end NewProof.Moving
end
