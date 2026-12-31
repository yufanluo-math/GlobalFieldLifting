module

public import NewProof.MixedTrial

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The second half of Lemma 8.2. Starting with the temporary data,
derive the congruence subgroup action, move each prime and reassemble
the local centers, carrying the uniformity data into the new stage. -/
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


theorem Trial.advance (trial : Trial W η ε ham w hij π (f Q₀) (t Q₀))
    (pr : Stage X S₀ S A ρ (d.comp δ₀) P₀ hh mark z F)
    (hI : I = Ideal.span {π}) (hπ : Irreducible π)
    (hp : addVal R (p:R) = e) (he : w < e) (hw : w = p^r)
    (hm : 3*w ≤ m) (ha : a+w = m+1)
    (hL : s < L) (hLm : m+1+e ≤ L)
    (ht : RegularMatrices f π s e i j Q₀ t)
    (marks : Marks p π hh P₀ (d.comp δ₀) ε)
    (cd : IsLocallyConstant δ₀) (sd : X.Supported S δ₀)
    (ce : IsLocallyConstant ε) (se : X.Supported S ε)
    (hη : ε.ker ≤ η.ker) (norm : P → ℕ)
    (places : ∀ b : B, X.prime b ∉ S → PrimeData X b p (norm (X.prime b)))
    (cyclo : ∀ b : B, X.prime b ∉ S → (ε (X.φ b)).val = proj I L (norm (X.prime b):R))
    (ar : ∃ χ : (widthReading (by omega : w ≤ m) A η).range →* (ZMod p)ˣ, NewProof.Moving.ArithmeticAt (m:=p) X (widthMap (by omega : w ≤ m) A η) χ p S)
    (st : Stable X mark F)
    (fresh : ∀ b, X.prime b ∉ S₀ → ∀ V (T : PrimeData X b p (norm (X.prime b))),
      RegularSite X b T s hij (f Q₀) t V → F b V)
    (avoid : Finset P) :
    ∃ (S' : Finset P) (C : G →* GL ι (trunc I (m+1))),
      S ⊆ S' ∧ Stage X S₀ S' C ρ (d.comp δ₀) P₀ hh mark z F ∧
      Agree ham (Nat.le.step ham) A C ∧ (∀ v ∈ S', v ∉ S → v ∉ avoid) := by
  have hw' : 1 ≤ w := hw.symm ▸ pow_pos (Fact.out : p.Prime).pos r
  have ha' : 2 ≤ a := by omega
  have pow : (p:R) ∈ I^w := by
    rw [hI,valuation_mem hπ,hp]; exact_mod_cast he.le
  have move := movement (by omega : w ≤ a) ha pow trial.agree pr.supp sd trial.det cd ce se ar
  let := trial.fin
  obtain ⟨S',C,inc,sup,lc,agree,resC,detC,_,old,new⟩ := mixed_step hI hπ hp he hw hm ha hh ham
    (hh.trans pr.ht) hL hLm hij ht marks pr.anchor pr.res cd sd hη norm places cyclo
    trial.agree trial.det trial.sel trial.dist trial.out trial.supp trial.lc trial.temp move avoid
  have ret := W.update (by omega : 1 ≤ a) st trial.keep (C:=C) old
  have centers : Centers X S' C (d.comp δ₀) mark z F := by
    refine ret.extend pr.marked ?_
    intro v hv h
    obtain ⟨_,b,hb,e,_,hn⟩ := new v hv h
    obtain ⟨V,hu,hreg⟩ := hn.regular (by omega)
    exact ⟨b,e,V,hu,fresh b (fun hx => hb (pr.initial hx)) V _ hreg⟩
  refine ⟨S',C,inc,⟨pr.initial.trans inc,fun l => inc (pr.marked l),pr.ht.step,
    sup,lc,pr.anchor.trans (agree.weaken ha'),resC,detC,centers⟩,agree,?_⟩
  exact fun v hv ho hm => (new v hv ho).1 (mem_union_left _ hm)

#print axioms Trial.advance
end NewProof.Mixed
end
