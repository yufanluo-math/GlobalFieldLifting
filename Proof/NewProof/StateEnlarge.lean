module

public import NewProof.StateWitness

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Reindexing the enlarged support. Every new label is attached to
a prescribed prolongation and the old injective marking is retained. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded NewProof.Moving NewProof.Inertia Matrix Finset
open NewProof.Mixed (localFrob localTame PrimeData)
variable {D I G P B Γ E ι k L : Type} [Field k] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E] [DecidableEq P]
    {X : Sites G P B} {σ : G →* Γ} {ρ : G →* GL ι k} {ε : G →* E}
    {p j h r : ℕ} [Fact p.Prime] [CharP k p]
variable {W : Base X σ ρ ε p r h} [Fintype D] [DecidableEq D] [Fintype L]
    {t : L → B} {b : B} {θ : G →* Vec D (p^r)} {u : Shape D ι k h}
    {V : X.decomp b →* GL ι (Alg D k h)}


theorem build_state (W : Base X σ ρ ε p r h) (lb : 2 ≤ j) (le : j ≤ h)
    (dt : X.Distinct t) (old : W.init ⊆ places X t)
    (U : G →* GL ι (Alg D k j)) (θ : G →* Vec D (p^r))
    (lc : IsLocallyConstant U) (ct : IsLocallyConstant θ)
    (su : X.Supported (places X t) U) (st : X.Supported (places X t) θ)
    (hr : ∀ g, resGL (le_trans (by decide : 1 ≤ 2) lb) (U g) = ρ g)
    (hd : ∀ g, GeneralLinearGroup.det (U g) =
      delta (le_trans (by decide : 1 ≤ 2) lb) (le.trans W.cap) g ρ θ)
    (w : L → Shape D ι k h)
    (wit : ∀ i, Witness W θ U le (t i) (w i))
    (hm : ∃ f : D × Kind ι k → L, Function.Injective f ∧
      ∀ z, X.prime (t (f z)) ∉ W.init ∧ w (f z) = .marked z.1 z.2) :
    Reached W D j := by
  choose V hv e using wit
  exact ⟨L,‹Fintype L›,t,⟨⟨lb,le,dt,old,U,θ,lc,ct,su,st,hr,hd,w,V,hv,e,hm⟩⟩⟩

namespace State
variable (A : State W D t j) {U : G →* GL ι (Alg D k (j+1))} (le : j+1 ≤ h)

theorem enlarge {S : Finset P} (inc : places X t ⊆ S)
    (hc : IsLocallyConstant U) (su : X.Supported S U)
    (pr : ∀ g, redGL (Nat.le_succ j) (U g) = A.A g)
    (hd : ∀ g, GeneralLinearGroup.det (U g) =
      delta (Nat.le_add_left 1 j) (le.trans W.cap) g ρ A.θ)
    (old : ∀ i, Witness W A.θ U le (t i) (A.label i))
    (new : ∀ z ∈ S, z ∉ places X t → ∃ b, X.prime b = z ∧
      ∃ u : Shape D ι k h, Witness W A.θ U le b u) : Reached W D (j+1) := by
  let Z := ↥(S \ places X t)
  have h (z : Z) := new z.val (mem_sdiff.mp z.property).1 (mem_sdiff.mp z.property).2
  choose q eq v hv using h
  have hq : X.Distinct q := by
    intro x y e
    exact Subtype.ext ((eq x).symm.trans (e.trans (eq y)))
  have ho : X.Avoids q (places X t) := fun i e =>
    (mem_sdiff.mp i.property).2 ((eq i) ▸ e)
  have pt : places X q = S \ places X t := by
    ext z
    simp only [places,mem_image,mem_univ,true_and,Function.comp_apply]
    constructor
    · rintro ⟨i,rfl⟩
      exact (eq i).symm ▸ i.property
    · intro hz
      exact ⟨⟨z,hz⟩,eq _⟩
  have ps : places X (Sum.elim t q) = S := by
    rw [union_places,pt,union_sdiff_of_subset inc]
  have hres (g) : resGL (Nat.le_add_left 1 j) (U g) = ρ g := by
    rw [← red_res A.hj (Nat.le_succ j),pr,A.residual]
  refine build_state W (A.lb.trans (Nat.le_succ _)) le (distinct_union A.dist hq ho)
    (ps.symm ▸ A.old.trans inc) U A.θ hc A.ct (ps.symm ▸ su) ?_ hres hd
    (Sum.elim A.label v) ?_ ?_
  · rw [ps]
    exact fun r hr => A.supt r (fun e => hr (inc e))
  · rintro (i|i)
    · exact old i
    · exact hv i
  · obtain ⟨f,inj,hf⟩ := A.marks
    exact ⟨Sum.inl ∘ f,Sum.inl_injective.comp inj,hf⟩

#print axioms enlarge
end State
end NewProof.Trunc
end
