module

public import NewProof.MixedChosenTrial
public import NewProof.MixedExactStep

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The chosen bases in the temporary step, followed by the ordinary
removal argument. The final principal conjugations are performed
only after applying the multipliers in these bases. -/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded Inertia Diagonal Mixed
open scoped PowerSeries.WithPiTopology
variable {R ι G P B D U k : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [CommGroup D] [Group U] [Field k]
    {X : Sites G P B} {I : Ideal R} {p w m a ℓ : ℕ} {z : Rˣ} {mark : ι → B}
    {inv : Invariants X p} [DecidableEq P] [Fact p.Prime] {π : R}
    [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete I R]
    [∀ n, Finite (trunc I n)] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [Finite D] [Finite U]
    {δ₀ : G →* D} {d : D →* Rˣ} {ε : G →* (trunc I ℓ)ˣ}
    {i j : ι} {q : R} {Y₀ : SpecialLinearGroup ι R}
    {A : G →* GL ι (trunc I m)} {F : Criterion X ι R} {S Sa : Finset P}
    {η : G →* U} {ν : U →* (ZMod p)ˣ} {ρ : G →* GL ι (R ⧸ I)}
    [Finite k] [TopologicalSpace k] [DiscreteTopology k] [CharP k p] [Algebra (ZMod p) k]

theorem step_in {b c r : ℕ} (W : Selection X S A (d.comp δ₀) mark z F)
    (basis : ι → GL ι R) (given : ∀ v i, W.atPrime v = mark i →
      Mixed.ImageIn (basis i) X (W.atPrime v) I i z (W.rep v))
    (ha : a ≤ m) (len : a+w = m+1) (hij : i ≠ j)
    (hb : LevelBounds k i b c w) (hw : 2 ≤ w) (hbc : b+c ≤ w-1) (hm : 3*w ≤ m)
    (hi : I = Ideal.span {π}) (hp : Irreducible π) (ch : (p:R) ∈ I^w)
    (s : trunc I (w+1) ≃+* Level k (w+1)) (hs : level k (w+1) PowerSeries.X = s (proj I (w+1) π))
    (hu : z.val = 1+π) (hz : z^(p^r) = 1)
    (hd : Function.Injective d) (cd : IsLocallyConstant (d.comp δ₀)) (sd : X.Supported S (d.comp δ₀))
    (ce : IsLocallyConstant ε) (se : X.Supported Sa ε) (hη : ε.ker ≤ η.ker)
    (cη : IsLocallyConstant η) (sη : X.Supported Sa η)
    (incl : Sa ⊆ S) (cA : IsLocallyConstant A) (sA : X.Supported S A)
    (hρ : ∀ g, GeneralLinearGroup.map (Graded.res I (by omega : 1 ≤ m)) (A g) = ρ g)
    (hdet : ∀ x, GeneralLinearGroup.det (A x) = Units.map (proj I m).toMonoidHom (d (δ₀ x)))
    (full : (joint ρ (d.comp δ₀) ε).map A = gamma (layerIdeal I m) 1)
    (dist : X.Distinct mark) (hmark : ∀ i, X.prime (mark i) ∈ S)
    (out : ∀ i, X.prime (mark i) ∉ Sa)
    (norm : P → ℕ) (tame : ∀ r, X.prime r ∉ Sa → PrimeData X r p (norm (X.prime r)))
    (hn : ∀ r, X.prime r ∉ Sa → η (X.φ r) = 1 → (norm (X.prime r) : ZMod (p^2)) = 1)
    (lit : Literature X Sa η ν inv) (fields : AtQuotients X Sa η p)
    (target : ∃ α, ρ α = 1 ∧ d (δ₀ α) = 1 ∧ η α = 1 ∧ (ε α).val = proj I ℓ q)
    (reg : ∀ V : GL ι R, frame V Y₀ ∈ gamma I w) :
    Nonempty (TrialIn basis W η ε ha w hij π q Y₀) := by
  let : Module (ZMod p) (T ι I w) := scalar ι ch
  have wm : w ≤ m := by omega
  let δ := d.comp δ₀
  let β := record A δ ε
  let σ := widthMap wm A η
  let Q := widthPart wm A η
  let : Finite (triples A δ ε) := finite_triples A d δ₀ ε
  obtain ⟨χ,hχ⟩ := width_char wm A η ν
  obtain ⟨ν',hν'⟩ := triple_char wm A δ hη ν
  have he (x) : ν' (β x) = χ (σ x) := DFunLike.congr_fun (hν'.trans hχ.symm) x
  have hν (x) (hx : ε x = 1) : χ (σ x) = 1 := by
    have e : χ (σ x) = ν (η x) := DFunLike.congr_fun hχ x
    rw [e,show η x = 1 from hη hx,map_one]
  have su : X.Supported S σ := width_supp wm sA (support_weaken sη incl)
  have le : σ.ker ≤ η.ker := by
    rw [show σ = widthMap wm A η from rfl,width_kernel]
    exact inf_le_right
  obtain ⟨ar⟩ := lit.inputs fields norm tame hn incl
    (widthReading wm A η).rangeRestrict_surjective (width_lc wm cA cη) su le hχ (action p Q)
  have localFacts (i) : ∃ u, ScalarFacts X (mark i) (χ.comp σ) inv u := by
    change ∃ u, ScalarFacts X (mark i) (χ.comp (widthMap wm A η)) inv u
    rw [hχ]
    exact lit.localField.scalar _ (out i)
  have presc (V : GL ι R) : ∃ x, σ x = 1 ∧ δ x = 1 ∧ (ε x).val = proj I ℓ q ∧
      A x = GeneralLinearGroup.map (proj I m) (frame V Y₀) := by
    obtain ⟨α,hα,hδ,hηα,hεα⟩ := target
    obtain ⟨g,hg,eg,_,ed,ee⟩ := prescribe (by omega : 1 ≤ w) (by omega : 1 ≤ m)
      (Units.map (proj I m).toMonoidHom) hρ hdet full hη hα hδ hηα (map_gamma (reg V) m)
    refine ⟨g,?_,ed,(congrArg Units.val ee).trans hεα,eg⟩
    change g ∈ (widthMap wm A η).ker
    rwa [width_kernel]
  exact trial_in (A:=matrixPart A δ ε) (δ:=detPart A δ ε) (EJ:=extraPart A δ ε) (β:=β)
    (σ:=σ) (Q:=Q) W basis given ha len hij hb hw hbc hm hi hp s hs hu hz rfl rfl
    (record_det hdet ε) hd (triple_image hi hdet full)
    (A.prod (δ.prod ε)).rangeRestrict_surjective (fun _ => rfl)
    (fun j => se _ (out j) _ (X.τmem _)) he hν (fun _ => rfl) (record_lc cA cd ce)
    (record_sup sA sd (support_weaken se incl)) (record_le A δ wm hη) su (width_kernel wm)
    ar (lit.boundary hχ) dist hmark localFacts presc

#print axioms step_in
end NewProof.Temporary
end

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



def OldChangeIn (basis : ι → GL ι R) (X : Sites G P B) (b : B) (I : Ideal R) (a : ℕ)
    (mark : ι → B) (z : Rˣ) (U V : X.decomp b →* GL ι R) : Prop :=
  ∃ (U' : X.decomp b →* GL ι R) (Y : GL ι R), Y ∈ gamma I a ∧
    (b ∉ Set.range mark → U' = U) ∧
    (∀ i, b = mark i → ChangeIn (basis i) X b I a i z U U') ∧
    ∀ g, V g = Y * U' g * Y⁻¹

def ExactStepIn (basis : ι → GL ι R) {W₀ : Criterion X ι R} {A : G →* GL ι (trunc I m)} {δ : G →* Rˣ}
    (W : Selection X S A δ mark z W₀) (ρ : G →* GL ι (R ⧸ I)) (ham : a ≤ m)
    (norm : P → ℕ) (s : ℕ) (hij : i ≠ j) (Q : R) (t : ℤ_[p] → SpecialLinearGroup ι R)
    (avoid : Finset P) : Prop :=
  ∃ (S' : Finset P) (C : G →* GL ι (trunc I (m+1))),
    S ⊆ S' ∧ X.Supported S' C ∧ IsLocallyConstant C ∧ Agree ham (Nat.le.step ham) A C ∧
    (∀ g, GeneralLinearGroup.map (res I (Nat.le_add_left 1 m)) (C g) = ρ g) ∧
    (∀ g, GeneralLinearGroup.det (C g) = Units.map (proj I (m+1)).toMonoidHom (δ g)) ∧
    (∀ v : S, ∃ V, LocalLift (X.decomp (W.atPrime v)) C δ V ∧
      OldChangeIn basis X (W.atPrime v) I a mark z (W.rep v) V) ∧
    ∀ q ∈ S', q ∉ S → q ∉ avoid ∧ ∃ b : B, X.prime b = q ∧
      X.Split (ρ.ker ⊓ δ.ker) b ∧
      ∃ T : PrimeData X b p (norm (X.prime b)), NewAt X b T C δ a m s hij Q t

theorem TrialIn.finish {basis : ι → GL ι R} (trial : TrialIn basis W η ε ham w hij π (f Q₀) (t Q₀))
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
    ExactStepIn basis W ρ ham norm s hij (f Q₀) t avoid := by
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

#print axioms TrialIn.finish
end NewProof.Mixed
end

noncomputable section
namespace NewProof.Temporary
open Matrix Graded Inertia Diagonal Mixed
open scoped PowerSeries.WithPiTopology
variable {R ι G P B D U k : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [CommGroup D] [Group U] [Field k]
    {X : Sites G P B} {I : Ideal R} {p w m a ℓ : ℕ} {z : Rˣ} {mark : ι → B}
    {inv : Invariants X p} [DecidableEq P] [Fact p.Prime] {π : R}
    [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete I R]
    [∀ n, Finite (trunc I n)] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [Finite D] [Finite U]
    {δ₀ : G →* D} {d : D →* Rˣ} {ε : G →* (trunc I ℓ)ˣ}
    {i j : ι} {q : R} {Y₀ : SpecialLinearGroup ι R}
    {A : G →* GL ι (trunc I m)} {F : Criterion X ι R} {S Sa : Finset P}
    {η : G →* U} {ν : U →* (ZMod p)ˣ} {ρ : G →* GL ι (R ⧸ I)}
    [Finite k] [TopologicalSpace k] [DiscreteTopology k] [CharP k p] [Algebra (ZMod p) k]

open IsDiscreteValuationRing
variable [Module (ZMod p) (R ⧸ I)] {e s h r : ℕ} {hh : 2 ≤ h}
    {P₀ : G →* GL ι (trunc I h)}
    {f : ℤ_[p] →+* R} {Q₀ : ℤ_[p]} {t : ℤ_[p] → SpecialLinearGroup ι R}

theorem individual_step_in {b c r₀ : ℕ} (W : Selection X S A (d.comp δ₀) mark z F)
    (basis : ι → GL ι R) (given : ∀ v i, W.atPrime v = mark i →
      Mixed.ImageIn (basis i) X (W.atPrime v) I i z (W.rep v))
    (ha : a ≤ m) (len : a+w = m+1) (hij : i ≠ j)
    (hb : LevelBounds k i b c w) (hw : 2 ≤ w) (hbc : b+c ≤ w-1) (hm : 3*w ≤ m)
    (hi : I = Ideal.span {π}) (hp : Irreducible π)
    (u : trunc I (w+1) ≃+* Level k (w+1)) (hs : level k (w+1) PowerSeries.X = u (proj I (w+1) π))
    (hu : z.val = 1+π) (hz : z^(p^r₀) = 1)
    (hd : Function.Injective d) (cd : IsLocallyConstant (d.comp δ₀)) (sd : X.Supported S (d.comp δ₀))
    (ce : IsLocallyConstant ε) (se : X.Supported Sa ε) (hη : ε.ker ≤ η.ker)
    (cη : IsLocallyConstant η) (sη : X.Supported Sa η)
    (incl : Sa ⊆ S) (cA : IsLocallyConstant A) (sA : X.Supported S A)
    (hρ : ∀ g, GeneralLinearGroup.map (Graded.res I (by omega : 1 ≤ m)) (A g) = ρ g)
    (hdet : ∀ x, GeneralLinearGroup.det (A x) = Units.map (proj I m).toMonoidHom (d (δ₀ x)))
    (marks : MarkedValues p π hh (by omega : 2 ≤ m) P₀ A (d.comp δ₀) ε)
    (dist : X.Distinct mark) (hmark : ∀ i, X.prime (mark i) ∈ S)
    (out : ∀ i, X.prime (mark i) ∉ Sa)
    (norm : P → ℕ) (tame : ∀ r, X.prime r ∉ Sa → PrimeData X r p (norm (X.prime r)))
    (hn : ∀ r, X.prime r ∉ Sa → η (X.φ r) = 1 → (norm (X.prime r) : ZMod (p^2)) = 1)
    (lit : Literature X Sa η ν inv) (fields : AtQuotients X Sa η p)
    (target : ∃ α, ρ α = 1 ∧ d (δ₀ α) = 1 ∧ η α = 1 ∧ (ε α).val = proj I ℓ (f Q₀))
    (hval : addVal R (p:R) = e) (he : w < e) (hpow : w = p^r)
    (hgap : w ≤ s-e) (hl : s < ℓ) (hlm : m+1+e ≤ ℓ)
    (cyclo : ∀ b : B, X.prime b ∉ Sa → (ε (X.φ b)).val = proj I ℓ (norm (X.prime b):R))
    (reg : RegularMatrices f π s e i j Q₀ t) (avoid : Finset P) :
    ExactStepIn basis W ρ ha norm s hij (f Q₀) t avoid := by
  have full := (marks.two.full i hi (firstTwo_agree _ A) hρ hdet).1
  have ch : (p:R) ∈ I^w := by
    rw [hi,valuation_mem hp,hval]
    exact_mod_cast he.le
  have frameOK (V : GL ι R) : frame V (t Q₀) ∈ gamma I w := by
    rw [hi]
    exact reg.base hgap V
  obtain ⟨tr⟩ := step_in W basis given ha len hij hb hw hbc hm hi hp ch u hs hu hz hd cd sd ce se hη
    cη sη incl cA sA hρ hdet full dist hmark out norm tame hn lit fields target frameOK
  obtain ⟨cd',sd'⟩ := base_change hd cd sd
  have off (b : B) (h : X.prime b ∉ S) : X.prime b ∉ Sa := fun e => h (incl e)
  refine tr.finish hi hp hval he hpow hm len hl hlm reg (by omega) marks.two hρ sA
    cd' sd' ce (support_weaken se incl) hη norm (fun b e => tame b (off b e))
    (fun b e => cyclo b (off b e)) ?_ avoid
  have wm : w ≤ m := by omega
  refine fields S incl _ (widthMap wm A η) (widthReading wm A η).rangeRestrict_surjective
    (width_lc wm cA cη) (width_supp wm sA (support_weaken sη incl)) ?_
  rw [width_kernel]
  exact inf_le_right

#print axioms individual_step_in
end NewProof.Temporary
end
