module

public import NewProof.MixedExactMarks
public import NewProof.MixedTrial
public import NewProof.MixedSmall

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The full old and new local conclusions of §8.2, retaining the
specified initial representatives and the actual diagonal multipliers. -/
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
    {ρ : G →* GL ι (R ⧸ I)}
    {S₀ : Finset P}

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [Finite U] [Finite D] [IsAdicComplete I R] [∀ j : ℕ, Finite (trunc I j)]
    [Module (ZMod p) (R ⧸ I)]
    {ham : a ≤ m} {W : Selection X S A (d.comp δ₀) mark z F}



def OldChange (X : Sites G P B) (b : B) (I : Ideal R) (a : ℕ)
    (mark : ι → B) (z : Rˣ) (U V : X.decomp b →* GL ι R) : Prop :=
  ∃ (U' : X.decomp b →* GL ι R) (Y : GL ι R), Y ∈ gamma I a ∧
    (b ∉ Set.range mark → U' = U) ∧
    (∀ i, b = mark i → DiagonalChange X b I a i z U U') ∧
    ∀ g, V g = Y * U' g * Y⁻¹

def ExactStep {W₀ : Criterion X ι R} {A : G →* GL ι (trunc I m)} {δ : G →* Rˣ}
    (W : Selection X S A δ mark z W₀) (ρ : G →* GL ι (R ⧸ I)) (ham : a ≤ m)
    (norm : P → ℕ) (s : ℕ) (hij : i ≠ j) (Q : R) (t : ℤ_[p] → SpecialLinearGroup ι R)
    (avoid : Finset P) : Prop :=
  ∃ (S' : Finset P) (C : G →* GL ι (trunc I (m+1))),
    S ⊆ S' ∧ X.Supported S' C ∧ IsLocallyConstant C ∧ Agree ham (Nat.le.step ham) A C ∧
    (∀ g, GeneralLinearGroup.map (res I (Nat.le_add_left 1 m)) (C g) = ρ g) ∧
    (∀ g, GeneralLinearGroup.det (C g) = Units.map (proj I (m+1)).toMonoidHom (δ g)) ∧
    (∀ v : S, ∃ V, LocalLift (X.decomp (W.atPrime v)) C δ V ∧
      OldChange X (W.atPrime v) I a mark z (W.rep v) V) ∧
    ∀ q ∈ S', q ∉ S → q ∉ avoid ∧ ∃ b : B, X.prime b = q ∧
      X.Split (ρ.ker ⊓ δ.ker) b ∧
      ∃ T : PrimeData X b p (norm (X.prime b)), NewAt X b T C δ a m s hij Q t

theorem Trial.finish (trial : Trial W η ε ham w hij π (f Q₀) (t Q₀))
    (hI : I = Ideal.span {π}) (hπ : Irreducible π)
    (hp : addVal R (p:R) = e) (he : w < e) (hw : w = p^r)
    (hm : 3*w ≤ m) (ha : a+w = m+1)
    (hL : s < L) (hLm : m+1+e ≤ L)
    (ht : RegularMatrices f π s e i j Q₀ t) (hm' : 2 ≤ m)
    (marks : Marks p π le_rfl (firstTwo hm' A) (d.comp δ₀) ε)
    (cr : ∀ g, GeneralLinearGroup.map (res I (by omega : 1 ≤ m)) (A g) = ρ g)
    (sup : X.Supported S A)
    (cd : IsLocallyConstant δ₀) (sd : X.Supported S δ₀)
    (ce : IsLocallyConstant ε) (se : X.Supported S ε)
    (hη : ε.ker ≤ η.ker) (norm : P → ℕ)
    (places : ∀ b : B, X.prime b ∉ S → PrimeData X b p (norm (X.prime b)))
    (cyclo : ∀ b : B, X.prime b ∉ S → (ε (X.φ b)).val = proj I L (norm (X.prime b):R))
    (ar : ∃ χ : (widthReading (by omega : w ≤ m) A η).range →* (ZMod p)ˣ,
      NewProof.Moving.ArithmeticAt (m:=p) X (widthMap (by omega : w ≤ m) A η) χ p S)
    (avoid : Finset P) :
    ExactStep W ρ ham norm s hij (f Q₀) t avoid := by
  have pow : (p:R) ∈ I^w := by
    rw [hI,valuation_mem hπ,hp]; exact_mod_cast he.le
  have move := movement (by omega : w ≤ a) ha pow trial.agree sup sd trial.det cd ce se ar
  let := trial.fin
  obtain ⟨S',C,inc,hs,lc,agree,resC,detC,_,old,new⟩ := mixed_step hI hπ hp he hw hm ha
    le_rfl ham hm' hL hLm hij ht marks (firstTwo_agree hm' A) cr cd sd hη norm places cyclo
    trial.agree trial.det trial.sel trial.dist trial.out trial.supp trial.lc trial.temp move avoid
  refine ⟨S',C,inc,hs,lc,agree,resC,detC,?_,?_⟩
  · intro v
    obtain ⟨U',hold,_,change,fixed⟩ := trial.keep v
    obtain ⟨Y,hY,V,hv,eq⟩ := old _ (by rw [W.at_eq]; exact v.property) U' hold
    exact ⟨V,hv,U',Y,hY,fixed,change,eq⟩
  · intro v hv ho
    obtain ⟨out,b,hb,eq,hsp,hn⟩ := new v hv ho
    refine ⟨fun h => out (mem_union_left _ h),b,eq,?_,places b hb,hn⟩
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := hsp hx
    exact ⟨hx₁,(congrArg d (show δ₀ x = 1 from hx₂)).trans (map_one _)⟩

#print axioms Trial.finish
end NewProof.Mixed
end
