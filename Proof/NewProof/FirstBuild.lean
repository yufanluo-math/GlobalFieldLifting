module

public import NewProof.FirstPartial
public import NewProof.FirstTwist

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Completing the first-order construction. Each use of Lemma 5.3
adds p+1 new primes. We keep all of them and mark one, without
changing any of the preceding local models. -/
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

variable [Fintype L] {t : L → B} {Y : Finset (D × Kind ι k)}

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [Fintype Γ] [Finite k] [Finite E]

open scoped Classical

theorem Partial.add (H : Partial W t Y) (Z : Sources W) (z : D × Kind ι k) :
    Done W (insert z Y) := by
  let w : Shape D ι k h := .marked z.1 z.2
  obtain ⟨f,R,dist,avoid,hR,hc,new⟩ := H.data.append Z w
  have hw (i) : Witness W (sndM R) (fstM R) W.two (f i) w := by
    have ho : X.prime (f i) ∉ W.init := fun e => avoid i (H.data.inc e)
    obtain ⟨sp,hf,ht⟩ := new i
    exact fresh_target ho sp (hR.lc.comp Prod.snd) (congrArg Prod.snd hf) (congrArg Prod.snd ht)
      (by decide : 1 ≤ 2) W.two _ (hR.lc.comp Prod.fst) hR.res
      (congrArg Prod.fst hf) (congrArg Prod.fst ht)
  refine ⟨L ⊕ ZMod (p+1),inferInstance,Sum.elim t f,⟨⟨R,distinct_union H.dist dist avoid,
    (union_places X t f).symm ▸ hR,Sum.elim H.label (fun _ => w),?_,?_⟩⟩⟩
  · rintro (i|i)
    · exact transport (H.wit i) (hc _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    · exact hw i
  · intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨Sum.inr 0,fun e => avoid 0 (H.data.inc e),rfl⟩
    · obtain ⟨i,out,eq⟩ := H.marks y hy
      exact ⟨Sum.inl i,out,eq⟩

theorem first_order (Z : Sources W) (D : Type) [Fintype D] [DecidableEq D] : Reached W D 2 := by
  classical
  let : Fintype (Kind ι k) := Fintype.ofFinite _
  have go : ∀ Y : Finset (D × Kind ι k), Done W Y := by
    intro Y
    induction Y using Finset.induction_on with
    | empty => exact start W
    | @insert z Y _ ih =>
      obtain ⟨L,inst,t,⟨H⟩⟩ := ih
      exact H.add Z z
  obtain ⟨L,inst,t,⟨H⟩⟩ := go univ
  exact H.finish (fun _ => mem_univ _)

theorem proposition_6_2 (Z : Sources W) (i₀ : ι) (lb : 2 ≤ j) (le : j ≤ h)
    (D : Type) [Fintype D] [DecidableEq D] : Reached W D j :=
  from_first Z i₀ (first_order Z) lb le D

#print axioms first_order
#print axioms proposition_6_2
end NewProof.Trunc
end
