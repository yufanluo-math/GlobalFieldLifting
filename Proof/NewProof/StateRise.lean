module

public import NewProof.StateEnlarge
public import NewProof.StateBatch

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Lifting by one at the cost of finitely many blocks. The source of
the old and new local data is the construction, not part of the
arithmetic hypotheses. -/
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

open NewProof.Blocks

namespace State
variable [Fintype I] [DecidableEq I] (F : State W (D × I) t j) (le : j+1 ≤ h)


variable [Finite k] [Finite E] [Fintype Γ] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [Module (ZMod p) k]
    {χ : Γ →* (ZMod p)ˣ} {inv : Invariants X p}

include le in
theorem step (i₀ : ι) {M : Type} [AddCommGroup M] [Module (ZMod p) M] [Finite M]
    (u : Kernel M (gamma (ι := ι) (aug D k (j+1)) j))
    (ar : ∀ a : Γ →* (M ≃ₗ[ZMod p] M), Nonempty (Inputs X σ a χ inv (places X t)))
    (th : ArithmeticAt X σ χ p (places X t))
    (big : let c := bound ι k D p r F.hj
           (c+c+c+c)*(p-1)*equationCount (GL ι (Alg D k j) × Extras k E D (p^r)) M p <
              Fintype.card I) :
    Reached W D (j+1) := by
  obtain ⟨s,S,U,hn,inc,lc,su,pr,det,old,new⟩ :=
    (F.batch le).advance i₀ F.lb u W.surj W.large ar th F.dist (F.batch_marks le) big ∅
  let A := F.select s hn
  have pr' (g) : redGL (Nat.le_succ j) (U g) = A.A g := pr g
  have hd (g) : GeneralLinearGroup.det (U g) =
      delta (Nat.le_add_left 1 j) (le.trans W.cap) g ρ A.θ :=
    (det g).trans (prescribed _ _ _ _ ε).symm
  apply A.enlarge le inc lc su pr' hd
  · intro i
    obtain ⟨C,hC,e⟩ := old i
    apply A.keep le i hC
    intro x
    rw [e,F.selected_target le s hn i x]
  · intro z hz out
    obtain ⟨_,b,hb,sp,hf,hφ,a,hτ⟩ := new z hz out
    have he : (F.atStage s (X.φ b)).2 = 1 := congrArg Prod.snd hf
    have hc : ε (X.φ b) = 1 := congrArg (fun x : Extras k E D (p^r) => x.1.2) he
    have ht : A.θ (X.φ b) = 1 := congrArg Prod.snd he
    exact ⟨b,hb,A.add_new le (hb.symm ▸ out) sp hc ht lc pr' hφ a hτ⟩

#print axioms step
end State
end NewProof.Trunc
end
