module

public import NewProof.MovingLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Picking one prime for all dual classes, the external quotient and the
previous cocycles. The simultaneous evaluations are on one group element. -/
noncomputable section
namespace NewProof.Moving
open Finset
variable {G P B Γ E I : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {m p : ℕ} {χ : Γ →* (ZMod m)ˣ}
  [DecidableEq P] {S : Finset P} [Fintype I]
local notation "A" => ZMod m
local notation "U" => Row Γ A

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem joint_read (ar : Arithmetic X σ χ p S) (T : Finset P) (inc : S ⊆ T)
    {F : G →* E} (hF : IsLocallyConstant (F : G → E))
    (d : I → G → U) (hd : ∀ i, Crossed σ (d i))
    (g : G) (hg : σ g = 1) (avoid : Finset P) :
    ∃ r : B, X.prime r ∉ T ∪ avoid ∧ X.Split σ.ker r ∧ F (X.φ r) = F g ∧
      (∀ i, d i (X.φ r) = d i g) ∧
      ∀ ψ : DualTests X σ χ T, ψ.val (X.φ r) = ψ.val g := by
  obtain ⟨c,rep⟩ := ar.finite T inc
  have h1 := lc_pair ar.cont hF Prod.mk
  have h2 := lc_tuple (Z := fun _ => U) d (fun i => (hd i).lc)
  have h3 := lc_tuple (Z := fun _ => Covectors Γ A)
    (fun ξ : ↥c => ξ.val.val) (fun ξ => ξ.val.property.1.lc)
  obtain ⟨r,hr,eq⟩ := ar.cheb.read (lc_pair h1 (lc_pair h2 h3 Prod.mk) Prod.mk) g (T ∪ avoid)
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
  obtain ⟨eσ,eF⟩ := Prod.mk.inj e₁
  obtain ⟨ed,eψ⟩ := Prod.mk.inj e₂
  have hs := eσ.trans hg
  have sn : X.prime r ∉ S := fun h => hr (mem_union_left _ (inc h))
  refine ⟨r,hr,ar.frob r sn hs,eF,congrFun ed,?_⟩
  intro ψ
  obtain ⟨ξ,hξ,w,hw⟩ := rep ψ
  exact (agree_on_kernel ψ ξ hw _ hs).trans
    ((congrFun eψ ⟨ξ,hξ⟩).trans (agree_on_kernel ψ ξ hw g hg).symm)

#print axioms joint_read
end NewProof.Moving
end
