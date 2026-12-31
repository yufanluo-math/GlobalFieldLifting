module

public import NewProof.MovingRegular

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Passage to any coefficient module, with all local conclusions.
The auxiliary ordering of Γ occurs only in the regular-module proof. -/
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

def CoboundaryAt (X : Sites G P B) (σ : G →* Γ)
    (ρ : Γ →* (M ≃ₗ[A] M)) (d : G → M) (r : B) : Prop :=
  ∃ a : M, ∀ g ∈ X.decomp r, d g = ρ (σ g) a - a

structure Cocycle (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (z : G → M) : Prop where
  lc : IsLocallyConstant z
  add : ∀ g h, z (g*h) = z g + ρ (σ g) (z h)

omit [DecidableEq P] [TopologicalSpace G] in
theorem CoboundaryAt.trivial {z : G → M} {r : B} (h : CoboundaryAt X σ ρ z r)
    (g : G) (hg : g ∈ X.decomp r) (hs : σ g = 1) : z g = 0 := by
  obtain ⟨a,ha⟩ := h
  simp [ha g hg,hs]

omit [TopologicalSpace G] in
theorem drop_support {z : G → M} {T W : Finset P} (sup : X.Supported S σ)
    (hl : ∀ r, X.prime r ∈ T → CoboundaryAt X σ ρ z r) (hu : Unram X (T ∪ W) z) :
    Unram X (S ∪ W) z := by
  intro t ht g hg
  by_cases h : X.prime t ∈ T
  · exact (hl t h).trivial g (X.ile t hg) (sup t (fun e => ht (mem_union_left _ e)) g hg)
  · exact hu t (fun e => (mem_union.mp e).elim h (fun e => ht (mem_union_right _ e))) g hg

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable [Fintype Γ] [NeZero m]

theorem module_moving (hp : 2 ≤ p)
    (ar : Arithmetic X σ χ p S) (ram : InertiaFacts X p S)
    (init : Origin X σ m p S F Q φ Δ) (k : ℕ) (hm : m = p ^ k)
    (ρ : Γ →* (M ≃ₗ[A] M)) (v : M) (avoid : Finset P) :
    ∃ (f : ZMod (p+1) → B) (z : G → M), X.Distinct f ∧ X.Avoids f (base X S Q ∪ avoid) ∧
      Cocycle σ ρ z ∧ (∀ r, X.prime r ∈ S → CoboundaryAt X σ ρ z r) ∧
      Unram X (base X (base X S Q) f) z ∧
      (∀ o, z (X.τ (Q o)) = -v ∧ z (X.φ (Q o)) = 0) ∧
      ∀ i, X.Split σ.ker (f i) ∧ F (X.φ (f i)) = F (φ*Δ) ∧
        z (X.τ (f i)) = v ∧ z (X.φ (f i)) = 0 := by
  let : LinearOrder Γ := LinearOrder.lift' (Fintype.equivFin Γ) (Fintype.equivFin Γ).injective
  obtain ⟨f,d,dist,avoid',hd,hl,hu,ho,hn⟩ := regular_moving hp ar ram init k hm avoid
  refine ⟨f,fun g => evalAt ρ v (d g),dist,avoid',⟨?_,?_⟩,?_,?_,?_,?_⟩
  · exact lc_pair hd.lc hd.lc (fun x _ => evalAt ρ v x)
  · intro g h
    rw [hd.add,map_add,evalAt_equivariant]
  · intro t ht
    obtain ⟨a,ha⟩ := hl t ht
    exact ⟨evalAt ρ v a,fun g hg => by simp only [ha g hg,map_sub,evalAt_equivariant]⟩
  · intro t ht g hg
    simp only [hu t ht g hg,map_zero]
  · intro o
    simp [(ho o).1,(ho o).2,evalAt_atom]
  · intro i
    obtain ⟨s,a,b,e⟩ := hn i
    exact ⟨s,a,by simp [b,evalAt_atom],by simp only [e,map_zero]⟩

#print axioms module_moving
#print axioms drop_support
end NewProof.Moving
end
