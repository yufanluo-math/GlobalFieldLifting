module

public import NewProof.MovingExtend

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Sum a cycle of one-prime solutions. The change of lift of Frobenius
is made at the end and fixes the external coordinate. -/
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


def total (c : I → C) (x : G) := ∑ i, (c i).d x

variable (c : I → Single X σ m S F Q φ Δ)

theorem total_coc : Crossed σ (total c) where
  lc := by
    have h := lc_tuple (Z := fun _ => U) (fun i => (c i).d) (fun i => (c i).coc.lc)
    exact lc_pair h h (fun x _ => ∑ i, x i)
  add g h := by
    simp only [total,fun i => (c i).coc.add g h,sum_add_distrib,map_sum]

theorem total_loc : LocallyTrivial X σ S (total c) := by
  intro t ht
  choose b hb using fun i => (c i).loc t ht
  refine ⟨∑ i, b i,?_⟩
  intro g hg
  simp only [total,fun i => hb i g hg,map_sum,sum_sub_distrib]

theorem total_new (hi : Function.Injective (Single.site ∘ c)) (i : I) :
    total c (X.τ (c i).r) = atom 1 := by
  classical
  exact new_inertia i (atom 1) (fun j => (c j).d (X.τ (c i).r)) (c i).newτ
    (fun j h => (c j).off (j := c i) (fun e => h (hi e)))

theorem total_un (z : ℤ) :
    Unram X (base X (base X S Q) (fun i => X.shift (c i).r z)) (total c) := by
  intro t ht g hg
  apply sum_eq_zero
  intro i _
  apply (c i).un t _ _ hg
  intro h
  apply ht
  rcases mem_insert.mp h with h|h
  · exact (mem_base _).mpr (.inr ⟨i,(X.shift_prime _ _).trans h.symm⟩)
  · exact mem_union_left _ h

theorem total_old (init : Origin X σ m p S F Q φ Δ)
    (v : ZMod (p+1) → C) (o : O) : total v (X.τ (Q o)) = -atom 1 := by
  have killed : p • (atom (1 : Γ) : U) = 0 := by
    rw [← init.first o, ← Nat.cast_smul_eq_nsmul A, ZMod.natCast_self, zero_smul]
  simp only [total,fun i => (v i).oldτ o]
  exact old_inertia p _ killed

omit [DecidableEq P] [DecidableEq Γ] in
theorem shifted_value [NeZero m] {r : B} {d : G → U} (hd : Crossed σ d)
    (split : X.Split σ.ker r) (e : U) (ht : d (X.τ r) = e)
    (b : A) (hφ : d (X.φ r) = b • e) : d (X.φ (X.shift r (-(b.val : ℤ)))) = 0 := by
  have t : σ (X.τ r) = 1 := split (X.ile _ (X.τmem _))
  have f : σ (X.φ r) = 1 := split (X.φmem _)
  rw [X.shift_φ,hd.onKernel _ _ f (by rw [map_zpow,t,one_zpow]),hd.onKernel.zpow _ t,hφ,ht,
    neg_smul,← Int.cast_smul_eq_zsmul A,Int.cast_natCast,ZMod.natCast_zmod_val,add_neg_cancel]

#print axioms total_coc
#print axioms total_new
#print axioms total_old
#print axioms shifted_value
end NewProof.Moving
end
