module

public import NewProof.TemporaryDuality
public import NewProof.TemporaryLiterature

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compact Poitou–Tate in the form used for temporary ramification

The finite coefficient statements are at any positive exponent m.
The compact pairing in the input lives on the two cohomology quotients,
and the trace is constructed from scalar reciprocity.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia
variable {G P B : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [DecidableEq P] {X : Sites G P B} {m : ℕ} {ε : G →* (ZMod m)ˣ} {inv : Invariants X m}
  {Sa : Finset P}
local notation "A" => ZMod m

structure Cohomology (X : Sites G P B) (Sa : Finset P) (ε : G →* Aˣ)
    (inv : Invariants X m) : Prop where
  finite : ∀ (Γ M : Type) [Group Γ] [Finite Γ] [AddCommGroup M] [Module A M] [Finite M]
    (σ : G →* Γ) (χ : Γ →* Aˣ) (ρ : Γ →* (M ≃ₗ[A] M))
    (S : Finset P), IsLocallyConstant σ → χ.comp σ = ε → Sa ⊆ S → X.Supported S σ →
      Finite (dualH1 X σ ρ χ S)
  restriction : ∀ (L : Type) [Fintype L] (t : L → B), X.Distinct t →
    Sa ⊆ places X t → ThirdInjection X ε t
  pairing : ∀ (Γ M : Type) [Group Γ] [Finite Γ] [AddCommGroup M] [Module A M] [Finite M]
    (σ : G →* Γ) (χ : Γ →* Aˣ) (ρ : Γ →* (M ≃ₗ[A] M))
    (L : Type) [Fintype L] (t : L → B) (lc : IsLocallyConstant σ), χ.comp σ = ε →
      X.Distinct t → Sa ⊆ places X t → ∀ (hs : X.Supported (places X t) σ)
        (H : TraceInputs X (χ.comp σ) inv t), Nondegenerate H ρ lc hs

theorem Cohomology.duality [NeZero m] (H : Cohomology X Sa ε inv)
    (bd : BoundaryLaw X ε inv) (recip : Reciprocity X Sa ε inv) :
    CompactDuality X Sa ε inv := by
  intro Γ M _ _ _ _ _ σ χ ρ L _ t lc he dt sub hs
  have T : TraceInputs X (χ.comp σ) inv t := by
    rw [he]
    exact ⟨H.restriction L t dt sub,recip L t dt sub,fun i => bd (t i)⟩
  exact ⟨realize T lc hs (H.finite Γ M σ χ ρ _ lc he sub hs)
    (H.pairing Γ M σ χ ρ L t lc he dt sub hs T)⟩

#print axioms Cohomology.duality
end NewProof.Temporary.PT
end
