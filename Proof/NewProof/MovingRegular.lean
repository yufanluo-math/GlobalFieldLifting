module

public import NewProof.MovingSum

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The common assertion of Lemmas 5.2 and 5.3 on the regular module.
The support is checked on all prolongations, the selected values on
the displayed ones. -/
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
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable [Fintype Γ] [LinearOrder Γ] [NeZero m]
local notation "C" => Single X σ m S F Q φ Δ

theorem regular_moving (hp : 2 ≤ p)
    (ar : Arithmetic X σ χ p S) (ram : InertiaFacts X p S)
    (init : Origin X σ m p S F Q φ Δ) (k : ℕ) (hm : m = p ^ k)
    (avoid : Finset P) :
    ∃ (f : ZMod (p+1) → B) (d : G → U), X.Distinct f ∧ X.Avoids f (base X S Q ∪ avoid) ∧
      Crossed σ d ∧ LocallyTrivial X σ S d ∧ Unram X (base X (base X S Q) f) d ∧
      (∀ o, d (X.τ (Q o)) = -atom 1 ∧ d (X.φ (Q o)) = 0) ∧
      ∀ i, X.Split σ.ker (f i) ∧ F (X.φ (f i)) = F (φ*Δ) ∧
        d (X.τ (f i)) = atom 1 ∧ d (X.φ (f i)) = 0 := by
  have ex := can_extend ar ram init k hm
  obtain ⟨c,b,hi,ha,hcycle⟩ := cycle («A» := A) hp (dagger χ).toAddMonoidHom
    (dagger_involutive χ) ex (atom 1) (fun c : C => c.norm ar init k hm) avoid
  let z := -(b.val : ℤ)
  let f i := X.shift (c i).r z
  have ep (i) : X.prime (f i) = (c i).site := X.shift_prime _ _
  refine ⟨f,total c,?_,?_,total_coc c,total_loc c,total_un c z,?_,?_⟩
  · intro i j e
    exact hi ((ep i).symm.trans (e.trans (ep j)))
  · intro i
    rw [ep]
    exact fun h => (mem_union.mp h).elim (c i).fresh (ha i)
  · intro o
    exact ⟨total_old init c o,sum_eq_zero (fun i _ => (c i).oldφ o)⟩
  intro i
  have hτ := total_new c hi i
  have hf := init.finite _ (c i).fresh _ (X.τmem _)
  refine ⟨?_,?_,?_,shifted_value (total_coc c) (c i).split _ hτ b (hcycle i)⟩
  · change X.decomp (X.shift _ _) ≤ σ.ker
    rw [X.shift_decomp]
    exact (c i).split
  · unfold f
    rw [X.shift_φ,map_mul,map_zpow,hf,one_zpow,mul_one,(c i).readF]
  · unfold f
    rw [X.shift_τ,hτ]

#print axioms regular_moving
end NewProof.Moving
end
