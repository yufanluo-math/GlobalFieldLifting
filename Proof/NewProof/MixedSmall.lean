module

public import NewProof.MixedAnchor

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Passing the arithmetic input to the small quotient. The original
cyclotomic field is retained, while the moving lemma only uses its
mod p character in the coefficient action. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix Finset
variable {G P B R ι : Type} [Group G] [TopologicalSpace G]
    [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq P]
    {X : Sites G P B} {I : Ideal R} {S S' : Finset P} {b : B}
    {a h m n p s : ℕ} {z : Rˣ} {mark : ι → B} {δ : G →* Rˣ}
    {A : G →* GL ι (trunc I m)} {C : G →* GL ι (trunc I n)}

variable {U : Type} [Group U] {η : G →* U} {w : ℕ}
    {ρ : G →* GL ι (R ⧸ I)} {P₀ : G →* GL ι (trunc I h)}
    {Sa S₀ : Finset P} {hh : 2 ≤ h} {F : Criterion X ι R}

def AtQuotients (X : Sites G P B) (Sa : Finset P) (η : G →* U) (p : ℕ) : Prop :=
  ∀ (S : Finset P), Sa ⊆ S → ∀ (Γ : Type) [Group Γ] [Finite Γ] (σ : G →* Γ),
    Function.Surjective σ → IsLocallyConstant σ → X.Supported S σ → σ.ker ≤ η.ker →
    ∃ χ, NewProof.Moving.ArithmeticAt (m:=p) X σ χ p S

omit [DecidableEq P] [TopologicalSpace G] in
theorem support_weaken {E : Type} [Group E] {χ : G →* E}
    (h : X.Supported S χ) (inc : S ⊆ S') : X.Supported S' χ :=
  fun b hb => h b (fun e => hb (inc e))

theorem small_theory [Finite U] [∀ j : ℕ, Finite (trunc I j)]
    (ar : AtQuotients X Sa η p) (old : Sa ⊆ S₀)
    (cη : IsLocallyConstant η) (sη : X.Supported Sa η) :
    SmallTheory X S₀ P₀ hh ρ δ mark z F η p w := by
  intro m hw S A pr
  have inc := old.trans pr.initial
  refine ar S inc _ (widthMap hw A η) (widthReading hw A η).rangeRestrict_surjective
    (width_lc hw pr.lc cη) (width_supp hw pr.supp (support_weaken sη inc)) ?_
  rw [width_kernel]
  exact inf_le_right

omit [DecidableEq P] in
theorem base_change {E : Type} [Group E] {d : E →* Rˣ} {δ₀ : G →* E}
    (hd : Function.Injective d) (ct : IsLocallyConstant (d.comp δ₀))
    (su : X.Supported S (d.comp δ₀)) : IsLocallyConstant δ₀ ∧ X.Supported S δ₀ := by
  constructor
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [ct.eventually_eq g] with x hx
    exact hd hx
  · intro b hb g hg
    exact hd ((su _ hb _ hg).trans (map_one _).symm)

#print axioms small_theory
end NewProof.Mixed
end
