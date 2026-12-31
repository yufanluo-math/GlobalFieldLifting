module

public import NewProof.MovingTransfer

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Lemma 5.2 with the specified finite quotient, the corrected homomorphism
and the local conjugations. The relation N with the earlier quotient is
used through the hypothesis on the image of inertia at q. -/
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

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
variable [Fintype Γ] [NeZero p] {J : Type} [Group J]
  {N : Subgroup E} {D : G →* E} {F : G →* J} {q : B}

/-- The target D factors through F. The statement keeps both the cocycle
and the resulting representation, so the exact lift can be reused. -/
theorem lemma_5_2 (hp : 2 ≤ p) (th : ArithmeticAt X σ χ p S)
    (hF : IsLocallyConstant (F : G → J)) (fin : ∃ W, X.Supported W F)
    (hD : IsLocallyConstant (D : G → E)) (factors : ∀ x y, F x = F y → D x = D y)
    (supp : X.Supported (insert (X.prime q) S) D)
    (hq : X.prime q ∉ S) (sq : X.Split σ.ker q)
    (ι : Kernel M N) (act : ι.Acts σ ρ D)
    (inN : ∀ g ∈ X.inertia q, D g ∈ N) (v : M) (hv : ι.inc v = D (X.τ q))
    (Δ : G) (hΔ : Δ ∈ ⁅σ.ker,σ.ker⁆) (avoid : Finset P) :
    ∃ (f : ZMod (p+1) → B) (z : G → M) (D' : G →* E), X.Distinct f ∧
      X.Avoids f (insert (X.prime q) S ∪ avoid) ∧ Cocycle σ ρ z ∧
      Unram X (insert (X.prime q) S ∪ univ.image (X.prime ∘ f)) z ∧
      (∀ g, D' g = ι.inc (z g) * D g) ∧ X.Supported (S ∪ univ.image (X.prime ∘ f)) D' ∧
      IsLocallyConstant (D' : G → E) ∧ (∀ g, D' g * (D g)⁻¹ ∈ N) ∧
      (∀ r, X.prime r ∈ S → X.ConjugateAt N D D' r ∧ (X.Split σ.ker r → X.FixedAt D D' r)) ∧
      ∀ i, X.Split σ.ker (f i) ∧ (∀ t ∈ X.inertia (f i), F t = 1) ∧
        F (X.φ (f i)) = F (X.φ q*Δ) ∧ z (X.τ (f i)) = v ∧ z (X.φ (f i)) = 0 ∧
        D' (X.τ (f i)) = D (X.τ q) ∧ D' (X.φ (f i)) = D (X.φ q*Δ) := by
  obtain ⟨f,z,dist,fresh,hz,hl,hu,hτ,_,hn⟩ :=
    transfer_cocycle hp th hF fin q hq sq Δ hΔ ρ v avoid
  let D' := Kernel.twist act hz
  have hc := Kernel.continuous act hz hD
  have hzero : D' (X.τ q) = 1 := by
    change ι.inc (z (X.τ q)) * _ = _
    rw [hτ,ι.neg,hv,inv_mul_cancel]
  have exp (g) (hg : g ∈ X.inertia q) : D' g ^ (p^1) = 1 := by
    rw [pow_one]
    exact ι.exponent (m := p) (N.mul_mem (ι.mem (z g)) (inN g hg))
  have old := th.ram.kill_hom hq hc 1 exp hzero
  refine ⟨f,z,D',dist,fresh,hz,hu,fun _ => rfl,?_,hc,Kernel.diff act hz,?_,?_⟩
  · intro r hr g hg
    by_cases e : X.prime r = X.prime q
    · exact old r e g hg
    have hs : X.prime r ∉ insert (X.prime q) S :=
      fun h => (mem_insert.mp h).elim e (fun he => hr (mem_union_left _ he))
    have ht : X.prime r ∉ insert (X.prime q) S ∪ univ.image (X.prime ∘ f) :=
      fun h => (mem_union.mp h).elim hs (fun he => hr (mem_union_right _ he))
    exact (Kernel.equal_of_zero act hz (hu r ht g hg)).trans (supp r hs g hg)
  · intro r hr
    exact ⟨Kernel.local_conj act hz (hl r hr),Kernel.fixed act hz (hl r hr)⟩
  · intro i
    obtain ⟨hs,u,e,ht,hφ⟩ := hn i
    refine ⟨hs,u,e,ht,hφ,?_,(Kernel.equal_of_zero act hz hφ).trans (factors _ _ e)⟩
    have ho := supp (f i) (fun h => fresh i (mem_union_left _ h)) _ (X.τmem _)
    change ι.inc (z (X.τ (f i))) * _ = _
    rw [ht,hv,ho,mul_one]

#print axioms lemma_5_2
end NewProof.Moving
end
