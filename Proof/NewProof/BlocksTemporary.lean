module

public import NewProof.BlocksFamily

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Combining the uniform polynomial argument with Lemma 5.1. We
do not assume that a nonempty specialization solves any equation. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => (M →ₗ[A] A)

variable {π : E →* J} {s : G → E} {c : G → G → M} {r : B}
  {ι : Kernel M π.ker}

variable [DecidableEq P] [Fact p.Prime] {inv : Invariants X p} {t : L → B}
open NewProof.Blocks

namespace Family
variable {d : ℕ} (F : Family X σ ρ π ι t I d)
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [Finite J] [Finite E] [Finite M]

theorem temporary (ar : Inputs X σ ρ χ inv (places X t)) (dt : X.Distinct t)
    (large : (d+d+d+d)*(p-1)*equationCount J M p < Fintype.card I)
    {W : Type} [Fintype W] (v : W → M) (span : Submodule.span A (Set.range v) = ⊤)
    (avoid : Finset P) :
    ∃ (a : Finset I) (q : W ⊕ W → B) (R : G →* E), a.Nonempty ∧ X.Distinct q ∧
      X.Avoids q (places X t ∪ avoid) ∧ IsLocallyConstant (R : G → E) ∧
      X.Supported (places X t ∪ places X q) R ∧ (∀ x, π (R x) = F.joint a x) ∧
      (∀ j, ∃ k ∈ π.ker, ∀ x : X.decomp (t j), R x = k * (F.old a j).hom x * k⁻¹) ∧
      ∀ i, X.Split σ.ker (q i) ∧ R (X.φ (q i)) ∈ π.ker ∧ R (X.τ (q i)) = ι.inc (signed v i) := by
  let old := ar.compact _ t dt (Subset.refl _)
  obtain ⟨a,hn,kill⟩ := F.select old large
  obtain ⟨q,R,dq,hq,lc,supp,proj,local',pr⟩ :=
    lemma_5_1 ar dt (F.lc a) (F.support a) (F.kernel a) (F.action a)
      (F.lift a) (F.old a) old kill v span (fun _ => 1) (fun _ => ⟨1,map_one _,map_one _⟩) avoid
  refine ⟨a,q,R,hn,dq,hq,lc,supp,proj,local',?_⟩
  intro i
  obtain ⟨sp,he,ht⟩ := pr i
  have one : both (fun _ : W => (1:J)) i = 1 := by cases i <;> rfl
  exact ⟨sp,(proj _).trans (he.trans one),ht⟩

#print axioms temporary
end Family
end NewProof.Inertia
end
