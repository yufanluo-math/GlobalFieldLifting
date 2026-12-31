module

public import NewProof.ElementaryLayer
public import NewProof.MovingBridge
public import NewProof.MixedIntegral

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The elementary action factors through the actual finite quotient whenever
the subgroup defining that quotient is sufficiently deep. -/
noncomputable section
namespace NewProof.Moving
open Matrix NewProof.Graded
variable {G Γ E : Type} [Group G] [Group Γ] [Group E] {σ : G →* Γ}
  {N : Subgroup E} {M : Type} [AddCommGroup M] {p : ℕ}
  [Module (ZMod p) M]

theorem Kernel.action_descend (i : Kernel M N) [N.Normal] (D : G →* E)
    (hs : Function.Surjective σ)
    (h : ∀ g ∈ σ.ker, ∀ x ∈ N, D g * x = x * D g) :
    ∃ ρ : Γ →* (M ≃ₗ[ZMod p] M), i.Acts σ ρ D := by
  obtain ⟨a,ha⟩ := i.action (p := p) D
  obtain ⟨s,hs⟩ := hs.hasRightInverse
  have incl : σ.ker ≤ a.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply LinearEquiv.ext
    intro v
    apply i.inj
    rw [ha,h g hg _ (i.mem _),mul_inv_cancel_right]
    rfl
  refine ⟨σ.liftOfRightInverse s hs ⟨a,incl⟩,fun g v => ?_⟩
  rw [← MonoidHom.comp_apply,MonoidHom.liftOfRightInverse_comp]
  exact ha _ _

variable {P B R ι J : Type} [Group J] [CommRing R] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  [Fintype Γ] [NeZero p] [DecidableEq P] {X : Sites G P B} {χ : Γ →* (ZMod p)ˣ}
  {S : Finset P} {I : Ideal R} {a w : ℕ} {D : G →* GL ι R}

theorem moving_gamma (hp : 2 ≤ p) (th : ArithmeticAt X σ χ p S)
    (hs : Function.Surjective σ)
    (small : w ≤ a) (nil : I^(a+w) = ⊥) (pow : (p : R) ∈ I^w)
    (deep : ∀ g ∈ σ.ker, D g ∈ principal I w)
    (un : ∀ r, X.prime r ∉ S → ∀ g ∈ X.inertia r, D g ∈ gamma I a)
    {ε : G →* J} (he : IsLocallyConstant (ε : G → J)) (su : X.Supported S ε) :
    Mixed.Moving p X σ.ker (gamma I a) S D ε := by
  have el := gamma_elementary (ι := ι) I a w small nil pow
  let := Mixed.gamma_normal (ι := ι) I a
  obtain ⟨ρ,hρ⟩ := el.kernel.action_descend (p := p) D hs (fun g hg x hx =>
    (layers_commute nil (gamma_principal hx) (deep g hg)).symm)
  exact moving_for_induction hp th hρ un he su

#print axioms Kernel.action_descend
#print axioms moving_gamma
end NewProof.Moving
end
