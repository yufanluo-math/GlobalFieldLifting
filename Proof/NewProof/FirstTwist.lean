module

public import NewProof.FirstLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! One application of the starting lemma. The extra splitting field
records the whole current representation, not just the matrix part. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded NewProof.Moving NewProof.Inertia Matrix Finset
open NewProof.Mixed (localFrob localTame PrimeData)
variable {D I G P B Γ E ι k L : Type} [Field k] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E] [DecidableEq P]
    {X : Sites G P B} {σ : G →* Γ} {ρ : G →* GL ι k} {ε : G →* E}
    {p j h r : ℕ} [Fact p.Prime] [CharP k p]

variable {W : Base X σ ρ ε p r h} [Fintype D] [DecidableEq D]
variable {S : Finset P} {A A' : G →* Pair D ι k (p^r)}
    {θ θ' : G →* Vec D (p^r)} {b : B} {v : Shape D ι k h}

namespace First
variable [Finite E] [Finite k] (H : First W S A)
variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Fintype Γ]

include H in
omit [DecidableEq P] [DecidableEq D] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [Fintype Γ] in
theorem record : FiniteQuotient X (A.prod ε) S := by
  let : Finite (Alg D k 2) := finite_alg
  have hc : IsLocallyConstant (A.prod ε) := lc_pair H.lc W.ext Prod.mk
  refine ⟨hc,⟨S,?_⟩,?_⟩
  · intro b hb g hg
    exact Prod.ext (H.supp b hb g hg) (W.ext_ram b (fun e => hb (H.inc e)) g hg)
  · intro b hb hu hf
    let T := W.tame b (fun e => hb (H.inc e))
    let R := (A.prod ε).comp (X.decomp b).subtype
    have eq : R = 1 := T.tame.unique R 1 (hc.comp_continuous continuous_subtype_val)
      (IsLocallyConstant.const 1) (fun x hx => hu _ (T.wild x hx)) (fun _ _ => rfl)
      hf (hu _ (X.τmem b))
    intro g hg
    change R ⟨g,hg⟩ = 1
    rw [eq]
    rfl

include H in
theorem append (Z : Sources W) (v : Shape D ι k h) :
    ∃ (f : ZMod (p+1) → B) (A' : G →* Pair D ι k (p^r)),
      X.Distinct f ∧ X.Avoids f S ∧ First W (S ∪ places X f) A' ∧
      (∀ b, X.prime b ∈ S → X.ConjugateAt (coupling D ι k (W.two.trans W.cap)) A A' b) ∧
      ∀ i, X.Split (ρ.ker ⊓ ε.ker) (f i) ∧ A' (X.φ (f i)) = 1 ∧ A' (X.τ (f i)) = pairOf W v := by
  let N := coupling D ι k (W.two.trans W.cap)
  let : N.Normal := coupling_normal _
  have h := coupling_elementary (D := D) (ι := ι) (k := k) (W.two.trans W.cap)
  obtain ⟨a,ha⟩ := h.kernel.action_descend (p := p^r) A W.surj
    (fun g hg x hx => h.commute _ (H.small g hg) _ hx)
  obtain ⟨u,hu⟩ := h.kernel.onto _ (pair_mem W v)
  obtain ⟨f,z,dist,avoid,cz,un,old,new⟩ := lemma_5_3 (Fact.out : p.Prime).two_le r rfl
    (Z.more_high H.inc) H.record a u ∅
  let R := Kernel.twist ha cz
  have sup : X.Supported (S ∪ places X f) R := by
    intro b hb g hg
    exact (Kernel.equal_of_zero ha cz (un b hb g hg)).trans
      (H.supp b (fun e => hb (mem_union_left _ e)) g hg)
  refine ⟨f,R,dist,fun i e => avoid i (mem_union_left _ e),
    H.close subset_union_left (Kernel.continuous ha cz H.lc) sup (Kernel.diff ha cz),
    fun b hb => Kernel.local_conj ha cz (old b hb),?_⟩
  intro i
  obtain ⟨sp,split,ht,hf⟩ := new i
  have eq (g) (hg : g ∈ X.decomp (f i)) : A g = 1 ∧ ε g = 1 := by
    have e := MonoidHom.mem_ker.mp (split hg)
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  refine ⟨fun g hg => ⟨W.large (sp hg),(eq g hg).2⟩,
    (Kernel.equal_of_zero ha cz hf).trans (eq _ (X.φmem _)).1,?_⟩
  change h.kernel.inc (z _) * A _ = _
  rw [ht,hu,(eq _ (X.ile _ (X.τmem _))).1,mul_one]

#print axioms append
end First
end NewProof.Trunc
end
