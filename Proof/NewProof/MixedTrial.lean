module

public import NewProof.MixedRegularSite
public import NewProof.MixedFactor
public import NewProof.MixedStep

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Isolating the first half of a mixed step. These are precisely
the temporary data before movement of the primes. The external
coordinate retains the determinant at full precision. -/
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


structure Trial (W : Selection X S A (d.comp δ₀) mark z F)
    (η : G →* U) (ε : G →* (trunc I L)ˣ) (ham : a ≤ m) (w : ℕ) (hij : i ≠ j)
    (π Q : R) (T₀ : SpecialLinearGroup ι R) where
  rep : G →* GL ι (trunc I (m+1))
  agree : Agree ham (Nat.le.step ham) A rep
  det : ∀ g, GeneralLinearGroup.det (rep g) =
      Units.map (proj I (m+1)).toMonoidHom (d (δ₀ g))
  Λ : Type
  fin : Fintype Λ
  sel : Λ → B
  dist : X.Distinct sel
  out : X.Avoids sel S
  supp : let _ := fin
         X.Supported (S ∪ univ.image (X.prime ∘ sel)) rep
  lc : IsLocallyConstant rep
  temp : ∀ l, X.Split (WidthKernel (layerIdeal I m) w A η) (sel l) ∧
      TemporaryAt X (sel l) (Nat.le.step ham) rep δ₀ ε hij π Q w T₀
  keep : ∀ v : S, Retains X (W.atPrime v) (W.rep v) rep (d.comp δ₀) a mark z

/-- All conditions available before making a temporary lift. -/
structure Stage (X : Sites G P B) (S₀ S : Finset P) (A : G →* GL ι (trunc I m))
    (ρ : G →* GL ι (R ⧸ I)) (δ : G →* Rˣ)
    (P₀ : G →* GL ι (trunc I h)) (hh : 2 ≤ h)
    (mark : ι → B) (z : Rˣ) (F : Criterion X ι R) : Prop where
  initial : S₀ ⊆ S
  marked : ∀ l, X.prime (mark l) ∈ S
  ht : h ≤ m
  supp : X.Supported S A
  lc : IsLocallyConstant A
  anchor : Agree hh (hh.trans ht) P₀ A
  res : ∀ g, GeneralLinearGroup.map (Graded.res I ((le_trans (by decide : 1 ≤ 2) hh).trans ht))
    (A g) = ρ g
  det : ∀ g, GeneralLinearGroup.det (A g) = Units.map (proj I m).toMonoidHom (δ g)
  centers : Centers X S A δ mark z F

omit [IsDomain R] [IsDiscreteValuationRing R] [DecidableEq P] in
theorem start_stage (hh : 2 ≤ h) (marked : ∀ l, X.prime (mark l) ∈ S₀)
    (hs : X.Supported S₀ P₀) (hc : IsLocallyConstant P₀)
    (hr : ∀ g, GeneralLinearGroup.map (res I (le_trans (by decide : 1 ≤ 2) hh)) (P₀ g) = ρ g)
    (hd : ∀ g, GeneralLinearGroup.det (P₀ g) = Units.map (proj I h).toMonoidHom (δ g))
    (hl : Centers X S₀ P₀ δ mark z F) :
    Stage X S₀ S₀ P₀ ρ δ P₀ hh mark z F :=
  ⟨Subset.rfl,marked,le_rfl,hs,hc,fun _ => rfl,hr,hd,hl⟩

#print axioms start_stage
end NewProof.Mixed
end
