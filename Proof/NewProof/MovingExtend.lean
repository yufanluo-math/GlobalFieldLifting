module

public import NewProof.MovingTags

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Construction with arbitrary off-diagonal entries, including the
empty list. No hypothesis postulates the existence of a solution. -/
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

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable [Fintype Γ] [NeZero m]

theorem off_diagonal (ar : Arithmetic X σ χ p S) (ram : InertiaFacts X p S)
    (init : Origin X σ m p S F Q φ Δ) (k : ℕ) (hm : m = p ^ k)
    (c : I → C) (dist : X.Distinct (fun i => (c i).r)) (x : I → U) (avoid : Finset P) :
    ∃ w : C, w.site ∉ avoid ∧
      ∀ i, w.site ≠ (c i).site ∧ (c i).cross w = x i ∧ w.cross (c i) = dagger χ (x i) := by
  let τ i := X.τ (c i).r
  have ht (i : I) : σ (τ i) = 1 := (c i).split (X.ile _ (X.τmem _))
  have hf (i : I) : F (τ i) = 1 := init.finite _ (c i).fresh _ (X.τmem _)
  obtain ⟨g,hg,fg,earlier,dual⟩ := prescribed_product χ ar.surj F τ ht hf x φ Δ init.ker init.comm
  obtain ⟨r,nr,sr,fr,dread,ψread⟩ := joint_read ar (base X S (tags c))
    (fun _ h => mem_union_left _ h) init.cont (fun i => (c i).d) (fun i => (c i).coc)
    g hg avoid
  have hr : X.prime r ∉ base X S (tags c) := fun h => nr (mem_union_left _ h)
  have test (ψ : DualTests X σ χ (base X S (tags c))) :
      ψ.val (X.φ r) (atom 1) =
      ∑ i, (ψ.val (X.τ (tags c i)) (tagφ χ x i) - ψ.val (X.φ (tags c i)) (tagτ O I Γ m i)) := by
    rw [ψread ψ,tags_pair c init x ψ.val ψ.property.1]
    exact dual _ ψ.property.1
  obtain ⟨d,hd,hl,hu,htau,old⟩ := pt_solve ar (tags c) r (tags_distinct c init dist)
    (tags_avoid c init) (tags_split c init) hr sr (tagφ χ x) (tagτ O I Γ m)
    (tags_mixed (I := I) init) test
  have hu' := tags_unram c ram k hm hd r hu (fun i => (old (.inr i)).2.1)
  have line (o : O) (z : G) (hz : z ∈ X.decomp (Q o)) : ∃ a : A, d z = a • atom 1 := by
    obtain ⟨a,b,h⟩ := (old (.inl o)).2.2 z hz
    change d z = a • (0 : U) + b • (-atom 1) at h
    exact ⟨-b,by rw [h,smul_zero,zero_add,smul_neg,neg_smul]⟩
  let w : C := ⟨r,d,fun h => hr (tags_subset c h),sr,fr.trans fg,hd,hl,hu',htau,
    (fun o => (old (.inl o)).1), (fun o => (old (.inl o)).2.1),line⟩
  refine ⟨w, fun h => nr (mem_union_right _ h), ?_⟩
  intro i
  refine ⟨fun e => hr ((mem_base _).mpr (.inr ⟨.inr i,e.symm⟩)),?_,(old (.inr i)).1⟩
  apply (dread i).trans
  apply earlier i _ (c i).coc ((c i).at_base init) (c i).newτ
  intro j hj
  exact (c i).off (j := c j) (fun e => hj (dist e.symm))

theorem can_extend (ar : Arithmetic X σ χ p S) (ram : InertiaFacts X p S)
    (init : Origin X σ m p S F Q φ Δ) (k : ℕ) (hm : m = p ^ k) :
    CanExtend (Single.site : C → P) Single.cross (dagger χ) := by
  intro req
  let c : ↥req.prev → C := fun i => i.val.1
  have apart : X.Distinct (fun i => (c i).r) := by
    intro i j h
    exact Subtype.ext (req.apart i.property j.property h)
  obtain ⟨w,hw,ev⟩ := off_diagonal ar ram init k hm c apart (fun i => i.val.2) req.avoid
  exact ⟨w,hw,fun e he => ev ⟨e,he⟩⟩

#print axioms off_diagonal
#print axioms can_extend
end NewProof.Moving
end
