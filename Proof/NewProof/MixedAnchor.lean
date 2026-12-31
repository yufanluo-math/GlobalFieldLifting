module

public import NewProof.MixedIteration

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The data fixed once and for all before the requested stopping
precision is known. In particular the set Sa precedes the choice of
the diagonal primes. The quantifier over unramified characters includes
both the finite and the full cyclotomic characters. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix Finset
variable {G P B R ι : Type} [Group G] [TopologicalSpace G]
    [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq P]
    {X : Sites G P B} {I : Ideal R} {S S' : Finset P} {b : B}
    {a h m n p s : ℕ} {z : Rˣ} {mark : ι → B} {δ : G →* Rˣ}
    {A : G →* GL ι (trunc I m)} {C : G →* GL ι (trunc I n)}

variable [Fact p.Prime] [Module (ZMod p) (R ⧸ I)]
    {ρ : G →* GL ι (R ⧸ I)} {P₀ : G →* GL ι (trunc I h)}
    {Sa S₀ : Finset P} {π : R} {hh : 2 ≤ h} {F : Criterion X ι R}


structure Anchor (X : Sites G P B) (Sa S₀ : Finset P) (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) (R ⧸ I)] (π : R) (hh : 2 ≤ h)
    (ρ : G →* GL ι (R ⧸ I)) (δ : G →* Rˣ) (P₀ : G →* GL ι (trunc I h))
    (mark : ι → B) (z : Rˣ) (F : Criterion X ι R) where
  old : Sa ⊆ S₀
  uniform : I = Ideal.span {π}
  residual : X.Supported Sa ρ
  lc : IsLocallyConstant P₀
  ram : X.Supported S₀ P₀
  ct : IsLocallyConstant δ
  support : X.Supported S₀ δ
  res : ∀ g, GeneralLinearGroup.map (Graded.res I (le_trans (by decide : 1 ≤ 2) hh))
    (P₀ g) = ρ g
  det : ∀ g, GeneralLinearGroup.det (P₀ g) = Units.map (proj I h).toMonoidHom (δ g)
  dist : X.Distinct mark
  marked : ∀ i, X.prime (mark i) ∈ S₀
  out : ∀ i, X.prime (mark i) ∉ Sa
  delta_tame : ∀ i, δ (X.τ (mark i)) = z
  delta_frob : ∀ i, δ (X.φ (mark i)) = 1
  marks : ∀ {E : Type} [Group E] (χ : G →* E), X.Supported Sa χ →
    Nonempty (Marks p π hh P₀ δ χ)
  chosen : Selection X S₀ P₀ δ mark z F

namespace Anchor
variable (Z : Anchor X Sa S₀ p π hh ρ δ P₀ mark z F)

omit [DecidableEq P] in
theorem chosen_mark (l : ι) :
    Z.chosen.atPrime ⟨X.prime (mark l),Z.marked l⟩ = mark l :=
  Z.chosen.at_mark l _

include Z in
omit [DecidableEq P] in
theorem full (i₀ : ι) {Y : Type} [Group Y] {χ : G →* Y}
    (hc : X.Supported Sa χ) {hm : 2 ≤ m} (eq : Agree hh hm P₀ A)
    (hd : ∀ g, GeneralLinearGroup.det (A g) = Units.map (proj I m).toMonoidHom (δ g)) :
    (joint ρ δ χ).map A = gamma (layerIdeal I m) 1 ∧
      DiagonalInertia (layerIdeal I m) (proj I m π) A χ := by
  obtain ⟨M⟩ := Z.marks χ hc
  exact M.full i₀ Z.uniform eq (eq.residual (by decide) Z.res) hd

variable [IsDomain R] [IsDiscreteValuationRing R] {i j : ι} {s : ℕ}

def tracked (Z : Anchor X Sa S₀ p π hh ρ δ P₀ mark z F) (norm : P → ℕ)
    (s : ℕ) (hij : i ≠ j) (Q : R) (t : ℤ_[p] → SpecialLinearGroup ι R) : Criterion X ι R :=
  History X S₀ P₀ δ mark z F Z.chosen norm s hij Q t

omit [DecidableEq P] in
theorem start (norm : P → ℕ) (s : ℕ) (hij : i ≠ j) (Q : R)
    (t : ℤ_[p] → SpecialLinearGroup ι R) :
    Stage X S₀ S₀ P₀ ρ δ P₀ hh mark z (Z.tracked norm s hij Q t) :=
  start_stage hh Z.marked Z.ram Z.lc Z.res Z.det (history_start Z.chosen norm s hij Q t)

#print axioms start
#print axioms full
end Anchor
end NewProof.Mixed
end
