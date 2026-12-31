module

public import NewProof.MixedAdvance

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The finite iteration in Proposition 9.4. A single level L suffices
up to a given final height N. The support is allowed to depend on N. -/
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


variable {N : ℕ}

def Prepare (X : Sites G P B) (S₀ : Finset P) (P₀ : G →* GL ι (trunc I h))
    (hh : 2 ≤ h) (ρ : G →* GL ι (R ⧸ I)) (d : D →* Rˣ) (δ₀ : G →* D)
    (mark : ι → B) (z : Rˣ) (F : Criterion X ι R)
    (η : G →* U) (ε : G →* (trunc I L)ˣ)
    (N w : ℕ) (hij : i ≠ j) (π Q : R) (T₀ : SpecialLinearGroup ι R) : Prop :=
  ∀ (m : ℕ), h ≤ m → m < N → ∀ (S : Finset P) (A : G →* GL ι (trunc I m)),
    Stage X S₀ S A ρ (d.comp δ₀) P₀ hh mark z F →
    ∀ W : Selection X S A (d.comp δ₀) mark z F, ∀ a, ∀ ham : a ≤ m, a+w = m+1 →
      Nonempty (Trial W η ε ham w hij π Q T₀)

def SmallTheory (X : Sites G P B) (S₀ : Finset P) (P₀ : G →* GL ι (trunc I h))
    (hh : 2 ≤ h) (ρ : G →* GL ι (R ⧸ I)) (δ : G →* Rˣ)
    (mark : ι → B) (z : Rˣ) (F : Criterion X ι R) (η : G →* U)
    (p w : ℕ) : Prop :=
  ∀ (m : ℕ) (hw : w ≤ m) (S : Finset P) (A : G →* GL ι (trunc I m)),
    Stage X S₀ S A ρ δ P₀ hh mark z F →
      ∃ χ, NewProof.Moving.ArithmeticAt (m:=p) X (widthMap hw A η) χ p S

theorem finite_iteration (init : Stage X S₀ S₀ P₀ ρ (d.comp δ₀) P₀ hh mark z F)
    (hI : I = Ideal.span {π}) (hπ : Irreducible π)
    (hp : addVal R (p:R) = e) (he : w < e) (hw : w = p^r)
    (hstart : 3*w ≤ h) (hN : h ≤ N) (hL : s < L) (hLN : N+e ≤ L)
    (ht : RegularMatrices f π s e i j Q₀ t)
    (marks : Marks p π hh P₀ (d.comp δ₀) ε)
    (cd : IsLocallyConstant δ₀) (sd : X.Supported S₀ δ₀)
    (ce : IsLocallyConstant ε) (se : X.Supported S₀ ε)
    (hη : ε.ker ≤ η.ker) (norm : P → ℕ)
    (places : ∀ b : B, X.prime b ∉ S₀ → PrimeData X b p (norm (X.prime b)))
    (cyclo : ∀ b : B, X.prime b ∉ S₀ → (ε (X.φ b)).val = proj I L (norm (X.prime b):R))
    (ar : SmallTheory X S₀ P₀ hh ρ (d.comp δ₀) mark z F η p w)
    (st : Stable X mark F)
    (fresh : ∀ b, X.prime b ∉ S₀ → ∀ V (T : PrimeData X b p (norm (X.prime b))),
      RegularSite X b T s hij (f Q₀) t V → F b V)
    (prep : Prepare X S₀ P₀ hh ρ d δ₀ mark z F η ε N w hij π (f Q₀) (t Q₀))
    (avoid : Finset P) :
    ∃ (S : Finset P) (C : G →* GL ι (trunc I N)),
      Stage X S₀ S C ρ (d.comp δ₀) P₀ hh mark z F ∧ (∀ v ∈ S, v ∉ S₀ → v ∉ avoid) := by
  have hw' : 1 ≤ w := hw.symm ▸ pow_pos (Fact.out : p.Prime).pos r
  suffices ∀ n : ℕ, h ≤ n → n ≤ N →
      ∃ (S : Finset P) (C : G →* GL ι (trunc I n)),
      Stage X S₀ S C ρ (d.comp δ₀) P₀ hh mark z F ∧ (∀ v ∈ S, v ∉ S₀ → v ∉ avoid) from
    this N hN le_rfl
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact fun _ => ⟨_,_,init,fun _ hv ho => False.elim (ho hv)⟩
  | succ m hm ih =>
    intro hn
    obtain ⟨S,A,pr,good⟩ := ih (by omega)
    obtain ⟨W⟩ := pr.centers.select
    let a := m+1-w
    have ham : a ≤ m := by dsimp [a]; omega
    have len : a+w = m+1 := by dsimp [a]; omega
    obtain ⟨trial⟩ := prep m hm hn S A pr W a ham len
    have old (b : B) (h : X.prime b ∉ S) := fun e => h (pr.initial e)
    obtain ⟨T,C,_,new,_,out⟩ :=
      trial.advance pr hI hπ hp he hw (hstart.trans hm) len hL (by omega) ht marks
        cd (fun b h => sd b (old b h)) ce (fun b h => se b (old b h)) hη norm
        (fun b h => places b (old b h)) (fun b h => cyclo b (old b h))
        (ar m (by omega) S A pr) st fresh avoid
    refine ⟨T,C,new,?_⟩
    intro v hv ho
    by_cases e : v ∈ S
    · exact good v e ho
    · exact out v hv e

#print axioms finite_iteration
end NewProof.Mixed
end
