module

public import GlobalProof.FrobFamilyStep
public import GlobalProof.Iteration

@[expose] public section


/-!
# Finite iteration with the displayed matrices

The arguments below use the same finite quotients, partial lifts and
restriction maps as the number-field proof. In the lifting step we impose
the lower and upper bounds separately on the differences of eigenvalues.
The upper bound enters only in the uniform depth of the local families.
-/

/- Adapted from NewProof.MixedAdvance. -/
-- Shared elaboration budget for the sections assembled in this module.
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 260000

noncomputable section
namespace NewProof.Mixed
open NewProof.Graded Matrix Finset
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


theorem Trial.advance_interval (trial : Trial W η ε ham w hij π (f Q₀) (t Q₀))
    (pr : Stage X S₀ S A ρ (d.comp δ₀) P₀ hh mark z F)
    (hI : I = Ideal.span {π}) (hπ : Irreducible π)
    (hp : addVal R (p:R) = e) (he : w < e) (hw : w = p^r)
    (hm : 3*w ≤ m) (ha : a+w = m+1)
    (hL : s < L) (hLm : m+1+e ≤ L)
    (ht : GlobalProof.FF.TameBounds.Matrices f π s e i j Q₀ t)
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
  obtain ⟨S',C,inc,sup,lc,agree,resC,detC,_,old,new⟩ := GlobalProof.FF.TameBounds.mixed_step_interval hI hπ hp he hw hm ha hh ham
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

#print axioms Trial.advance_interval
end NewProof.Mixed
end

/- Adapted from NewProof.MixedIteration. -/
noncomputable section
namespace NewProof.Mixed
open NewProof.Graded Matrix Finset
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

theorem finite_iteration_interval (init : Stage X S₀ S₀ P₀ ρ (d.comp δ₀) P₀ hh mark z F)
    (hI : I = Ideal.span {π}) (hπ : Irreducible π)
    (hp : addVal R (p:R) = e) (he : w < e) (hw : w = p^r)
    (hstart : 3*w ≤ h) (hN : h ≤ N) (hL : s < L) (hLN : N+e ≤ L)
    (ht : GlobalProof.FF.TameBounds.Matrices f π s e i j Q₀ t)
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
      trial.advance_interval pr hI hπ hp he hw (hstart.trans hm) len hL (by omega) ht marks
        cd (fun b h => sd b (old b h)) ce (fun b h => se b (old b h)) hη norm
        (fun b h => places b (old b h)) (fun b h => cyclo b (old b h))
        (ar m (by omega) S A pr) st fresh avoid
    refine ⟨T,C,new,?_⟩
    intro v hv ho
    by_cases e : v ∈ S
    · exact good v e ho
    · exact out v hv e

#print axioms finite_iteration_interval
end NewProof.Mixed
end

/- Adapted from NewProof.MixedFinite. -/
noncomputable section
namespace NewProof.Mixed
open NewProof.Graded Matrix Finset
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

theorem iterate_interval (di : Function.Injective d)
    (hπ : Irreducible π)
    (hp : addVal R (p:R) = e) (he : w < e) (hw : w = p^r)
    (hstart : 3*w ≤ h) (hN : h ≤ N) (hL : s < L) (hLN : N+e ≤ L)
    (ht : GlobalProof.FF.TameBounds.Matrices f π s e i j Q₀ t)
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
  obtain ⟨S,C,pr,out⟩ := finite_iteration_interval (Z.start norm s hij (f Q₀) t) Z.uniform hπ hp he hw
    hstart hN hL hLN ht marks cd sd ce (support_weaken se Z.old) hη norm
    (fun b e => places b (ho b e)) (fun b e => cyclo b (ho b e))
    (small_theory ar Z.old cη sη) (history_stable Z.chosen norm s hij (f Q₀) t)
    (fun _ e _ T ht => Or.inr (Or.inr ⟨e,T,ht⟩)) prep avoid
  exact ⟨S,C,pr,out,support_weaken sd pr.initial,fun χ hχ =>
    (Z.full i hχ pr.anchor pr.det).1⟩

#print axioms iterate_interval
end Anchor
end NewProof.Mixed
end

/- Adapted from NewProof.TemporaryPrepare. -/
noncomputable section
namespace NewProof.Temporary
open Matrix NewProof.Graded Inertia Diagonal Mixed IsDiscreteValuationRing
open scoped PowerSeries.WithPiTopology
variable {R ι G P B D U k : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [CommGroup D] [Group U] [Field k]
    {X : Sites G P B} {I : Ideal R} {p w ℓ h e s N : ℕ} {z : Rˣ} {mark : ι → B}
    {inv : Invariants X p} [DecidableEq P] [Fact p.Prime] {π : R}
    [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete I R]
    [∀ n, Finite (trunc I n)] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [Finite D] [Finite U]
    {δ₀ : G →* D} {d : D →* Rˣ} {ε : G →* (trunc I ℓ)ˣ}
    {i j : ι} {f : ℤ_[p] →+* R} {Q₀ : ℤ_[p]} {t : ℤ_[p] → SpecialLinearGroup ι R}
    {P₀ : G →* GL ι (trunc I h)} {F F' : Criterion X ι R} {S₀ Sa : Finset P}
    {η : G →* U} {ν : U →* (ZMod p)ˣ} {ρ : G →* GL ι (R ⧸ I)}
    [Finite k] [TopologicalSpace k] [DiscreteTopology k] [CharP k p] [Algebra (ZMod p) k]
    [Module (ZMod p) (R ⧸ I)] {hh : 2 ≤ h}
    {b c r : ℕ}

theorem prepare_interval (Z : Anchor X Sa S₀ p π hh ρ (d.comp δ₀) P₀ mark z F)
    (hij : i ≠ j) (hb : LevelBounds k i b c w) (hw : 2 ≤ w)
    (hbc : b+c ≤ w-1) (hstart : 3*w ≤ h)
    (hπ : Irreducible π) (hp : addVal R (p:R) = e) (he : w < e) (hgap : w ≤ s-e)
    (u : trunc I (w+1) ≃+* Level k (w+1))
    (hu : level k (w+1) PowerSeries.X = u (proj I (w+1) π))
    (hz : z.val = 1+π) (hz' : z^(p^r) = 1)
    (hd : Function.Injective d)
    (ce : IsLocallyConstant ε) (se : X.Supported Sa ε) (hη : ε.ker ≤ η.ker)
    (cη : IsLocallyConstant η) (sη : X.Supported Sa η)
    (norm : P → ℕ) (tame : ∀ r, X.prime r ∉ Sa → PrimeData X r p (norm (X.prime r)))
    (hn : ∀ r, X.prime r ∉ Sa → η (X.φ r) = 1 → (norm (X.prime r) : ZMod (p^2)) = 1)
    (lit : Literature X Sa η ν inv) (fields : AtQuotients X Sa η p)
    (target : ∃ α, ρ α = 1 ∧ d (δ₀ α) = 1 ∧ η α = 1 ∧ (ε α).val = proj I ℓ (f Q₀))
    (reg : GlobalProof.FF.TameBounds.Matrices f π s e i j Q₀ t) :
    Prepare X S₀ P₀ hh ρ d δ₀ mark z F' η ε N w hij π (f Q₀) (t Q₀) := by
  intro m hm _ S A st W a ha len
  have full := (Z.full i se st.anchor st.det).1
  have ch : (p:R) ∈ I^w := by
    rw [Z.uniform,valuation_mem hπ,hp]
    exact_mod_cast he.le
  have frameOK (V : GL ι R) : frame V (t Q₀) ∈ gamma I w := by
    rw [Z.uniform]
    exact reg.base hgap V
  exact step W ha len hij hb hw hbc (hstart.trans hm) Z.uniform hπ ch u hu hz hz'
    hd Z.ct (support_weaken Z.support st.initial) ce se hη cη sη (Z.old.trans st.initial)
    st.lc st.supp st.res st.det full Z.dist st.marked Z.out norm tame hn lit fields target frameOK

/-- The finite mixed iteration, discharging the temporary preparation
premise of the downstream iteration theorem. -/
theorem iterate_interval {r' : ℕ} (Z : Anchor X Sa S₀ p π hh ρ (d.comp δ₀) P₀ mark z F)
    (hij : i ≠ j) (hb : LevelBounds k i b c w) (hw : 2 ≤ w)
    (hbc : b+c ≤ w-1) (hstart : 3*w ≤ h) (hpow : w = p^r)
    (hN : h ≤ N) (hL : s < ℓ) (hLN : N+e ≤ ℓ)
    (hπ : Irreducible π) (hp : addVal R (p:R) = e) (he : w < e) (hgap : w ≤ s-e)
    (u : trunc I (w+1) ≃+* Level k (w+1))
    (hu : level k (w+1) PowerSeries.X = u (proj I (w+1) π))
    (hz : z.val = 1+π) (hz' : z^(p^r') = 1)
    (hd : Function.Injective d)
    (ce : IsLocallyConstant ε) (se : X.Supported Sa ε) (hη : ε.ker ≤ η.ker)
    (cη : IsLocallyConstant η) (sη : X.Supported Sa η)
    (norm : P → ℕ) (tame : ∀ r, X.prime r ∉ Sa → PrimeData X r p (norm (X.prime r)))
    (cyclo : ∀ r, X.prime r ∉ Sa → (ε (X.φ r)).val = proj I ℓ (norm (X.prime r):R))
    (hn : ∀ r, X.prime r ∉ Sa → η (X.φ r) = 1 → (norm (X.prime r) : ZMod (p^2)) = 1)
    (lit : Literature X Sa η ν inv) (fields : AtQuotients X Sa η p)
    (target : ∃ α, ρ α = 1 ∧ d (δ₀ α) = 1 ∧ η α = 1 ∧ (ε α).val = proj I ℓ (f Q₀))
    (reg : GlobalProof.FF.TameBounds.Matrices f π s e i j Q₀ t) (avoid : Finset P) :
    ∃ (S : Finset P) (C : G →* GL ι (trunc I N)),
      Stage X S₀ S C ρ (d.comp δ₀) P₀ hh mark z (Z.tracked norm s hij (f Q₀) t) ∧
      (∀ v ∈ S, v ∉ S₀ → v ∉ avoid) ∧ X.Supported S δ₀ ∧
      (∀ {Y : Type} [Group Y] (χ : G →* Y), X.Supported Sa χ →
        (joint ρ (d.comp δ₀) χ).map C = gamma (layerIdeal I N) 1) :=
  Z.iterate_interval hd hπ hp he hpow hstart hN hL hLN reg ce se hη cη sη norm tame cyclo fields
    (prepare_interval Z hij hb hw hbc hstart hπ hp he hgap u hu hz hz' hd
      ce se hη cη sη norm tame hn lit fields target reg) avoid

#print axioms prepare_interval
#print axioms iterate_interval
end NewProof.Temporary
end
