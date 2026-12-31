module

public import NewProof.TemporaryTranspose
public import NewProof.TemporaryThirdInjection

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Three arithmetic theorems on the quotient by outside inertia

At any finite set of places containing the required ones we ask for
finiteness of continuous H¹, injectivity of the H³ localization for
the scalar module, and surjectivity of the Pontryagin transpose of
compact cup product with the canonical scalar trace.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia
set_option maxRecDepth 7500
set_option maxHeartbeats 360000
variable {G P B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [DecidableEq P]
  {m : ℕ} {X : Sites G P B} {ε : G →* (ZMod m)ˣ} {inv : Invariants X m}
  {Sa : Finset P} {Q : Finset P → Type}
  [∀ S, Group (Q S)] [∀ S, TopologicalSpace (Q S)] [∀ S, IsTopologicalGroup (Q S)]
  {π : ∀ S, G →* Q S} {H : ∀ S, ByInertia X S (π S)}
local notation "A" => ZMod m

structure QuotientLaws (X : Sites G P B) (Sa : Finset P) (ε : G →* Aˣ)
    (inv : Invariants X m) (π : ∀ S, G →* Q S) (H : ∀ S, ByInertia X S (π S)) : Prop where
  finite : ∀ (S : Finset P), Sa ⊆ S → ∀ (T : Selmer.Action A (Q S)),
    Finite T.M → Finite T.H1
  localization : ∀ (L : Type) [Fintype L] (t : L → B), X.Distinct t → Sa ⊆ places X t →
    ∀ ω : Q (places X t) →* Aˣ, IsLocallyConstant ω → ω.comp (π (places X t)) = ε →
      Function.Injective (localization₃ X t (π (places X t)) (H _).quotient.continuous ω)
  duality : ∀ (L : Type) [Fintype L] (t : L → B), X.Distinct t → Sa ⊆ places X t →
    ∀ (Γ M : Type) [Group Γ] [Finite Γ] [AddCommGroup M] [Module A M] [Finite M]
      [TopologicalSpace M] [DiscreteTopology M] (σ : Q (places X t) →* Γ)
      (χ : Γ →* Aˣ) (ρ : Γ →* (M ≃ₗ[A] M)) (lc : IsLocallyConstant σ),
      χ.comp (σ.comp (π (places X t))) = ε →
      ∀ T : TraceInputs X (χ.comp (σ.comp (π (places X t)))) inv t,
        Function.Surjective ((H (places X t)).transpose (ρ:=ρ) lc T)

theorem QuotientLaws.cohomology [NeZero m] (h : QuotientLaws X Sa ε inv π H)
    (lc : IsLocallyConstant ε) (su : X.Supported Sa ε) :
    Cohomology X Sa ε inv := by
  constructor
  · intro Γ M _ _ _ _ _ σ χ ρ S hc _ sub hs
    obtain ⟨τ,ht,rfl⟩ := (H S).descend_hom hc hs
    apply (H S).finite_dual (ρ:=ρ) (χ:=χ) ht
    apply h.finite S sub
    change Finite (M →ₗ[A] A)
    exact Finite.of_injective _ LinearMap.coe_injective
  · intro L _ t dt sub
    have hs : X.Supported (places X t) ε := fun b hb => su b (fun a => hb (sub a))
    obtain ⟨ω,ho,he⟩ := (H _).descend_hom lc hs
    rw [he]
    exact (H _).third_injection (h.localization L t dt sub ω ho he.symm)
  · intro Γ M _ _ _ _ _ σ χ ρ L _ t hc he dt sub hs T
    obtain ⟨τ,ht,rfl⟩ := (H _).descend_hom hc hs
    let : TopologicalSpace M := ⊥
    let : DiscreteTopology M := ⟨rfl⟩
    exact (H _).detects ht T (h.duality L t dt sub Γ M τ χ ρ ht he T)

#print axioms QuotientLaws.cohomology
end NewProof.Temporary.PT
end
