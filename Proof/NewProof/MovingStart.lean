module

public import NewProof.MovingModule

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Lemma 5.3. The finite extension is allowed arbitrary ramification.
Enlargement by its ramification set is undone on all inertia groups. -/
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
variable {M : Type} [AddCommGroup M] [Module (ZMod m) M] 
  {ρ : Γ →* (M ≃ₗ[ZMod m] M)}


structure ArithmeticAt (X : Sites G P B) (σ : G →* Γ) (χ : Γ →* Aˣ)
    (p : ℕ) (S : Finset P) : Prop where
  ar : ∀ T, S ⊆ T → Nonempty (Arithmetic X σ χ p T)
  ram : InertiaFacts X p S

omit [DecidableEq P] in
theorem InertiaFacts.mono {T : Finset P} (h : InertiaFacts X p S) (le : S ⊆ T) :
    InertiaFacts X p T where
  conj := h.conj
  generator r hr := h.generator r (fun e => hr (le e))

/-- Finiteness of the ramification set in a finite extension, and
generation of the unramified decomposition quotient by Frobenius. -/
structure FiniteQuotient (X : Sites G P B) (F : G →* E) (S : Finset P) : Prop where
  cont : IsLocallyConstant (F : G → E)
  support : ∃ W, X.Supported W F
  frob : ∀ r, X.prime r ∉ S → (∀ t ∈ X.inertia r, F t = 1) →
    F (X.φ r) = 1 → X.Split F.ker r

omit [TopologicalSpace G] in
theorem base_empty : base X S (fun e : Empty => e.elim) = S := by
  ext v
  simp [mem_base]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable [Fintype Γ] [NeZero m]

theorem lemma_5_3 (hp : 2 ≤ p) (k : ℕ) (hm : m = p ^ k)
    (theory : ArithmeticAt X σ χ p S) (ext : FiniteQuotient X F S)
    (ρ : Γ →* (M ≃ₗ[A] M)) (v : M) (avoid : Finset P) :
    ∃ (f : ZMod (p+1) → B) (z : G → M), X.Distinct f ∧ X.Avoids f (S ∪ avoid) ∧
      Cocycle σ ρ z ∧ Unram X (S ∪ univ.image (X.prime ∘ f)) z ∧
      (∀ r, X.prime r ∈ S → CoboundaryAt X σ ρ z r) ∧
      ∀ i, X.Split σ.ker (f i) ∧ X.Split F.ker (f i) ∧ z (X.τ (f i)) = v ∧ z (X.φ (f i)) = 0 := by
  obtain ⟨W,hW⟩ := ext.support
  let T := S ∪ W
  have inc : S ⊆ T := subset_union_left
  obtain ⟨ar⟩ := theory.ar T inc
  obtain ⟨orig⟩ := theory.ar S (Subset.refl _)
  have init : Origin X σ m p T F (fun e : Empty => e.elim) 1 1 :=
    { apart := fun i => i.elim
      outside := fun i => i.elim
      split := fun i => i.elim
      first := fun i => i.elim
      finite := by
        rw [base_empty]
        exact fun r h => hW r (fun e => h (mem_union_right _ e))
      cont := ext.cont
      ker := map_one σ
      eval := fun _ _ f h => by simp [h.one]
      comm := Subgroup.one_mem _ }
  obtain ⟨f,z,hd,ha,hz,hl,hu,_,hn⟩ := module_moving hp ar (theory.ram.mono inc) init k hm ρ v avoid
  rw [base_empty] at ha hu
  refine ⟨f,z,hd,?_,hz,drop_support orig.support hl hu,fun r h => hl r (inc h),?_⟩
  · intro i h
    exact ha i ((mem_union.mp h).elim (fun e => mem_union_left _ (inc e)) (mem_union_right _))
  intro i
  obtain ⟨sp,hf,ht,hφ⟩ := hn i
  have ht' : X.prime (f i) ∉ T := fun h => ha i (mem_union_left _ h)
  exact ⟨sp,ext.frob _ (fun h => ht' (inc h))
    (hW _ (fun h => ht' (mem_union_right _ h))) (by simpa using hf),ht,hφ⟩

#print axioms lemma_5_3
end NewProof.Moving
end
