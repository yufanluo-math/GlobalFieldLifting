module

public import NewProof.MixedSmall

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The finite-height part of Proposition 9.4, up to the construction
of the temporary lift. The initial data are independent of N and the
marks give the congruence image on the kernel of the full character. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix Finset
variable {G P B R ι : Type} [Group G] [TopologicalSpace G]
    [CommRing R] [Fintype ι] [DecidableEq ι] [DecidableEq P]
    {X : Sites G P B} {I : Ideal R} {S S' : Finset P} {b : B}
    {a h m n p s : ℕ} {z : Rˣ} {mark : ι → B} {δ : G →* Rˣ}
    {A : G →* GL ι (trunc I m)} {C : G →* GL ι (trunc I n)}

open IsDiscreteValuationRing
variable [IsDomain R] [IsDiscreteValuationRing R] [Fact p.Prime]
    {norm : P → ℕ} {q : ℕ} {i j : ι} {hij : i ≠ j} {Q : R}
    {t : ℤ_[p] → SpecialLinearGroup ι R} {F : Criterion X ι R}
    {T : PrimeData X b p q} {σ : X.decomp b →* GL ι R}

variable {D U : Type} [CommGroup D] [Group U]
    {w L e r : ℕ} {ε : G →* (trunc I L)ˣ} {η : G →* U} {d : D →* Rˣ} {δ₀ : G →* D}
    {f : ℤ_[p] →+* R} {Q₀ : ℤ_[p]} {π : R}
    {ρ : G →* GL ι (R ⧸ I)} {P₀ : G →* GL ι (trunc I h)}
    {S₀ : Finset P}

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [Finite U] [Finite D] [IsAdicComplete I R] [∀ j : ℕ, Finite (trunc I j)]
    [Module (ZMod p) (R ⧸ I)]
    {hh : 2 ≤ h} {ham : a ≤ m} {W : Selection X S A (d.comp δ₀) mark z F}

variable {Sa : Finset P} {N : ℕ}
    (Z : Anchor X Sa S₀ p π hh ρ (d.comp δ₀) P₀ mark z F)

namespace Anchor

theorem iterate (di : Function.Injective d)
    (hπ : Irreducible π)
    (hp : addVal R (p:R) = e) (he : w < e) (hw : w = p^r)
    (hstart : 3*w ≤ h) (hN : h ≤ N) (hL : s < L) (hLN : N+e ≤ L)
    (ht : RegularMatrices f π s e i j Q₀ t)
    (ce : IsLocallyConstant ε) (se : X.Supported Sa ε)
    (hη : ε.ker ≤ η.ker) (cη : IsLocallyConstant η) (sη : X.Supported Sa η)
    (norm : P → ℕ)
    (places : ∀ b : B, X.prime b ∉ Sa → PrimeData X b p (norm (X.prime b)))
    (cyclo : ∀ b : B, X.prime b ∉ Sa → (ε (X.φ b)).val = proj I L (norm (X.prime b):R))
    (ar : AtQuotients X Sa η p)
    (prep : Prepare X S₀ P₀ hh ρ d δ₀ mark z (Z.tracked norm s hij (f Q₀) t)
      η ε N w hij π (f Q₀) (t Q₀))
    (avoid : Finset P) :
    ∃ (S : Finset P) (C : G →* GL ι (trunc I N)),
      Stage X S₀ S C ρ (d.comp δ₀) P₀ hh mark z (Z.tracked norm s hij (f Q₀) t) ∧
      (∀ v ∈ S, v ∉ S₀ → v ∉ avoid) ∧ X.Supported S δ₀ ∧
      (∀ {Y : Type} [Group Y] (χ : G →* Y), X.Supported Sa χ →
        (joint ρ (d.comp δ₀) χ).map C = gamma (layerIdeal I N) 1) := by
  obtain ⟨marks⟩ := Z.marks ε se
  obtain ⟨cd,sd⟩ := base_change di Z.ct Z.support
  have ho (b : B) (out : X.prime b ∉ S₀) : X.prime b ∉ Sa := fun h => out (Z.old h)
  obtain ⟨S,C,pr,out⟩ := finite_iteration (Z.start norm s hij (f Q₀) t) Z.uniform hπ hp he hw
    hstart hN hL hLN ht marks cd sd ce (support_weaken se Z.old) hη norm
    (fun b e => places b (ho b e)) (fun b e => cyclo b (ho b e))
    (small_theory ar Z.old cη sη) (history_stable Z.chosen norm s hij (f Q₀) t)
    (fun _ e _ T ht => Or.inr (Or.inr ⟨e,T,ht⟩)) prep avoid
  exact ⟨S,C,pr,out,support_weaken sd pr.initial,fun χ hχ =>
    (Z.full i hχ pr.anchor pr.det).1⟩

#print axioms iterate
end Anchor
end NewProof.Mixed
end
