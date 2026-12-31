module

public import NewProof.MovingLemma
public import NewProof.MixedMoving

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The precise specialization used in the mixed-characteristic induction.
Changing a lift by an N-valued function does not change its action on N. -/
noncomputable section
namespace NewProof.Moving
open Finset
variable {G P B Γ E I : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [DecidableEq P] {S : Finset P} [Fintype I]
local notation "A" => ZMod p
local notation "U" => Row Γ A

variable {M : Type} [AddCommGroup M] [Module (ZMod p) M]
  {ρ : Γ →* (M ≃ₗ[ZMod p] M)}

variable {N : Subgroup E} {D D₀ : G →* E} {ι : Kernel M N}

omit [TopologicalSpace G] [DecidableEq P] in
theorem Kernel.commutes {x : E} (hx : x ∈ N) (a : M) : x * ι.inc a = ι.inc a * x := by
  obtain ⟨b,rfl⟩ := ι.onto _ hx
  rw [← ι.add,← ι.add,add_comm]

omit [TopologicalSpace G] [DecidableEq P] in
theorem Kernel.Acts.close (act : ι.Acts σ ρ D₀) (cl : Mixed.Close N D₀ D) :
    ι.Acts σ ρ D := by
  intro g a
  have h := Kernel.commutes (ι := ι) (cl g) (ρ (σ g) a)
  conv_lhs => rw [act]
  rw [act] at h
  apply mul_right_cancel (b := D g * (D₀ g)⁻¹)
  rw [← h]
  simp [mul_assoc]

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable [Fintype Γ] [NeZero p] {J : Type} [Group J]

theorem moving_for_induction (hp : 2 ≤ p) (th : ArithmeticAt X σ χ p S)
    (act : ι.Acts σ ρ D₀) (base_un : ∀ r, X.prime r ∉ S → ∀ g ∈ X.inertia r, D₀ g ∈ N)
    {ε : G →* J} (he : IsLocallyConstant (ε : G → J)) (su : X.Supported S ε) :
    Mixed.Moving p X σ.ker N S D₀ ε := by
  intro s avoid q D inc hq sq supp hc cl ht Δ hΔ
  have ts : ArithmeticAt X σ χ p s :=
    ⟨fun T h => th.ar T (inc.trans h),th.ram.mono inc⟩
  have fs : X.Supported (insert (X.prime q) s) (D.prod ε) := by
    intro r hr g hg
    have hr' : X.prime r ∉ S := fun h => hr (mem_insert_of_mem (inc h))
    exact Prod.ext (supp r hr g hg) (su r hr' g hg)
  have cf : IsLocallyConstant (D.prod ε : G → E × J) := lc_pair hc he Prod.mk
  have inN (g : G) (hg : g ∈ X.inertia q) : D g ∈ N := by
    have h := N.mul_mem (cl g) (base_un q (fun h => hq (inc h)) g hg)
    rwa [inv_mul_cancel_right] at h
  obtain ⟨v,hv⟩ := ι.onto _ ht
  obtain ⟨f,_,D',dist,ha,_,_,_,hs,hc',hcl,hl,hn⟩ := lemma_5_2 hp ts cf ⟨_,fs⟩ hc
    (fun _ _ e => congrArg Prod.fst e) supp hq sq ι (act.close cl) inN v hv Δ hΔ avoid
  refine ⟨f,dist,ha,D',hs,hc',hcl,hl,?_⟩
  intro i
  obtain ⟨h,_,hf,_,_,ht,hφ⟩ := hn i
  exact ⟨h,congrArg Prod.snd hf,ht,hφ⟩

#print axioms moving_for_induction
end NewProof.Moving
end
