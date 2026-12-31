module

public import GlobalProof.FrobFamilyNorm
public import NewProof.MixedChosenStep

@[expose] public section


/-!
# Temporary ramification with the valuation interval

These are the four applications of the matrix hypothesis in MixedLocal,
MixedStep and MixedChosenStep. Only base and replacement are used.
-/
noncomputable section
namespace GlobalProof.FF.TameBounds
open NewProof Matrix NewProof.Graded NewProof.Mixed
set_option maxRecDepth 11000
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 190000

section
open Graded Matrix IsDiscreteValuationRing
variable {G P B D R ι : Type} [Group G] [TopologicalSpace G] [CommGroup D]
variable [CommRing R] [Fintype ι] [DecidableEq ι]
variable {X : Sites G P B} {b : B} {I : Ideal R} {i j : ι}
variable {n a m w L q p : ℕ}

variable [IsDomain R] [IsDiscreteValuationRing R] {π : R} {s e : ℕ}

variable [Fact p.Prime] {f : ℤ_[p] →+* R} {Q₀ : ℤ_[p]}
variable {t : ℤ_[p] → SpecialLinearGroup ι R} {δ : G →* D} {d : D →* Rˣ}
variable {ε : G →* (trunc I L)ˣ} {ρ : G →* GL ι (R ⧸ I)}
variable {A : G →* GL ι (trunc I n)} {hij : i ≠ j}

variable [Finite D] [IsAdicComplete I R] [∀ h, Finite (trunc I h)]

theorem localLiftInterval (T : PrimeData X b p q) (hI : I = Ideal.span {π})
    (hπ : Irreducible π) (hp : (p:R) ∈ I) (hn : 1 ≤ n) (hL : s < L) (hLn : n+e ≤ L)
    (ht : Matrices f π s e i j Q₀ t) (hc : IsLocallyConstant A)
    (hρ : ∀ g, GeneralLinearGroup.map (res I hn) (A g) = ρ g) (hspl : X.Split ρ.ker b)
    (hd : IsLocallyConstant δ) (hu : ∀ g ∈ X.inertia b, δ g = 1)
    (hε : (ε (X.φ b)).val = proj I L (q:R))
    (hg : NormGoal I a m n L hij (f Q₀) (t Q₀) ((δ.prod ε) (X.φ b))
      (A (X.τ b)) (A (X.φ b))) (d : D →* Rˣ) :
    X.Split (ρ.ker ⊓ δ.ker) b ∧ NewAt X b T A (d.comp δ) a m s hij (f Q₀) t := by
  subst I
  let J := Ideal.span {π}
  obtain ⟨hδ,he,U,y,hya,hym,hτ,hφ⟩ := hg
  have hsδ := T.unramified hd hu hδ
  have hq : π^L ∣ (q:R) - f Q₀ := by
    have h' := Ideal.Quotient.eq.mp (hε.symm.trans he)
    rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h'
  obtain ⟨hs,hf,hr⟩ := ht.replacement hπ hij U y hL hLn hq
  have hA (g : X.decomp b) : A g ∈ principal (layerIdeal J n) 1 := by
    rw [principal_eq_ker (layer_kernel J hn),MonoidHom.mem_ker,hρ]
    exact hspl g.property
  let M := A.comp (X.decomp b).subtype
  have hM : IsLocallyConstant M := hc.comp_continuous continuous_subtype_val
  obtain ⟨σ,hw,hF,hT,hg,hl⟩ := T.tame.integral T.coprime hp hM hA
    (frame_det U _) (frame_det U _) hr (hφ.trans hf.symm) hτ
  refine ⟨le_inf hspl hsδ,hs,σ,U,y,⟨?_,hl⟩,hw,hya,hym,hF,hT⟩
  intro g
  refine ⟨(hg g).1,?_⟩
  rw [(hg g).2,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hsδ g.property),map_one]
end

section
open Graded Matrix IsDiscreteValuationRing
variable {G P B D R ι U Λ : Type} [Group G] [TopologicalSpace G] [DecidableEq P]
  [CommGroup D] [Finite D] [Group U] [Fintype ι] [DecidableEq ι] [Fintype Λ]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {X : Sites G P B} {S : Finset P} {I : Ideal R} {π : R} {i j : ι}
  {p r w m a h L s e : ℕ} [Fact p.Prime] [Module (ZMod p) (R ⧸ I)]
  [IsAdicComplete I R] [∀ k, Finite (trunc I k)]
  {f : ℤ_[p] →+* R} {Q₀ : ℤ_[p]} {t : ℤ_[p] → SpecialLinearGroup ι R}
  {ρ : G →* GL ι (R ⧸ I)} {δ : G →* D} {d : D →* Rˣ}
  {ε : G →* (trunc I L)ˣ} {η : G →* U}
  {P₀ : G →* GL ι (trunc I h)} {Pm : G →* GL ι (trunc I m)}
  {A₀ : G →* GL ι (trunc I (m+1))}

theorem mixed_step_interval (hI : I = Ideal.span {π}) (hπ : Irreducible π)
    (hp : addVal R (p:R) = e) (he : w < e) (hw : w = p^r)
    (hm : 3*w ≤ m) (ha : a+w = m+1) (hh : 2 ≤ h) (ham : a ≤ m) (hm' : 2 ≤ m)
    (hL : s < L) (hLm : m+1+e ≤ L) (hij : i ≠ j)
    (ht : Matrices f π s e i j Q₀ t)
    (marks : Marks p π hh P₀ (d.comp δ) ε)
    (hinit : Agree hh hm' P₀ Pm)
    (hρ : ∀ g, GeneralLinearGroup.map (res I (by omega)) (Pm g) = ρ g)
    (hδ : IsLocallyConstant δ) (hδS : X.Supported S δ)
    (hη : ε.ker ≤ η.ker) (norm : P → ℕ)
    (places : ∀ b : B, X.prime b ∉ S → PrimeData X b p (norm (X.prime b)))
    (cyclo : ∀ b : B, X.prime b ∉ S → (ε (X.φ b)).val = proj I L (norm (X.prime b):R))
    (agree : Agree ham (Nat.le.step ham) Pm A₀)
    (det : ∀ g, GeneralLinearGroup.det (A₀ g) =
      Units.map (proj I (m+1)).toMonoidHom (d (δ g)))
    (sel : Λ → B) (hinj : X.Distinct sel) (havoid : X.Avoids sel S)
    (hsupp : X.Supported (S ∪ Finset.univ.image (X.prime ∘ sel)) A₀)
    (hlc : IsLocallyConstant A₀)
    (htemp : ∀ l, X.Split (WidthKernel (layerIdeal I m) w Pm η) (sel l) ∧
      TemporaryAt X (sel l) (Nat.le.step ham) A₀ δ ε hij π (f Q₀) w (t Q₀))
    (move : Moving p X (WidthKernel (layerIdeal I m) w Pm η)
      (gamma (layerIdeal I (m+1)) a) S A₀ (δ.prod ε))
    (avoid : Finset P) :
    ∃ (S' : Finset P) (A : G →* GL ι (trunc I (m+1))),
      S ⊆ S' ∧ X.Supported S' A ∧ IsLocallyConstant A ∧ Agree ham (Nat.le.step ham) Pm A ∧
      (∀ g, GeneralLinearGroup.map (res I (Nat.le_add_left 1 m)) (A g) = ρ g) ∧
      (∀ g, GeneralLinearGroup.det (A g) = Units.map (proj I (m+1)).toMonoidHom (d (δ g))) ∧
      (joint ρ (d.comp δ) ε).map A = gamma (layerIdeal I (m+1)) 1 ∧
      (∀ b, X.prime b ∈ S → ∀ σ : X.decomp b →* GL ι R, OldTarget X b A₀ (d.comp δ) a σ →
        ∃ U ∈ gamma (ι:=ι) I a, ∃ σ' : X.decomp b →* GL ι R,
          LocalLift (X.decomp b) A (d.comp δ) σ' ∧ ∀ g, σ' g = U * σ g * U⁻¹) ∧
      ∀ q ∈ S', q ∉ S → q ∉ avoid ∪ Finset.univ.image (X.prime ∘ sel) ∧
        ∃ (b : B) (hb : X.prime b ∉ S), X.prime b = q ∧ X.Split (ρ.ker ⊓ δ.ker) b ∧
          NewAt X b (places b hb) A (d.comp δ) a m s hij (f Q₀) t := by
  have hp' : p.Prime := Fact.out
  have hw' : 1 ≤ w := hw.symm ▸ pow_pos hp'.pos r
  have ha' : 2 ≤ a := by omega
  have hne : I ≠ ⊤ := by rw [hI]; exact fun h => hπ.not_isUnit (Ideal.span_singleton_eq_top.mp h)
  have hz : (p:R) ∈ I^(w+1) := by
    rw [hI,valuation_mem hπ,hp]; exact_mod_cast he
  have hpI : (p:R) ∈ I := Ideal.pow_le_self (by omega) hz
  have hzn : (p:trunc I (m+1)) ∈ (layerIdeal I (m+1))^(w+1) := by
    rw [layerIdeal,← Ideal.map_pow,← map_natCast (proj I (m+1))]
    exact Ideal.mem_map_of_mem _ hz
  have hρ₀ := agree.residual (by omega) hρ
  obtain ⟨hD,hd⟩ := marks.full i hI (hinit.trans (agree.weaken ha')) hρ₀ det
  let : IsLocalRing (trunc I (m+1)) := local_trunc hne (by omega)
  have ht' (l) := And.intro (htemp l).1 ((htemp l).2.input hI hπ ha d det)
  obtain ⟨S',A,hS,hA,hc,hcl,hD',hold,hnew⟩ :=
    mixed_after_temporary i (layer_span_one hI _) hp' hw hzn (layer_nilpotent I _)
      hD (show joint ρ (d.comp δ) ε ≤ ε.ker from inf_le_right) hd
      (agree.width (by omega) hη) (by omega) move avoid sel hinj havoid hsupp hlc ht'
  have he' := agree.close hcl
  have hr := he'.residual (by omega) hρ
  refine ⟨S',A,hS,hA,hc,he',hr,fun g => (hcl.determinant g).trans (det g),hD',?_,?_⟩
  · intro b hb σ hσ
    exact (hσ.update (hold b hb).1).lift i hne (by omega) (by omega)
  · intro q hq hq'
    obtain ⟨havoid',b,hb,hK,hg⟩ := hnew q hq hq'
    have hb' : X.prime b ∉ S := hb.symm ▸ hq'
    have hspl : X.Split ρ.ker b :=
      (show X.decomp b ≤ _ from hK).trans (width_residual hw' (by omega) hρ)
    exact ⟨havoid',b,hb',hb,localLiftInterval (places b hb') hI hπ hpI (by omega) hL hLm ht hc
      hr hspl hδ (hδS b hb') (cyclo b hb') hg d⟩
end

section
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



theorem finish {basis : ι → GL ι R} (trial : TrialIn basis W η ε ham w hij π (f Q₀) (t Q₀))
    (hI : I = Ideal.span {π}) (hπ : Irreducible π)
    (hp : addVal R (p:R) = e) (he : w < e) (hw : w = p^r)
    (hm : 3*w ≤ m) (ha : a+w = m+1)
    (hL : s < L) (hLm : m+1+e ≤ L)
    (ht : Matrices f π s e i j Q₀ t) (hm' : 2 ≤ m)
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
  obtain ⟨S',C,inc,hs,lc,agree,resC,detC,_,old,new⟩ := mixed_step_interval hI hπ hp he hw hm ha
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
end

section
open NewProof.Temporary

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

theorem individual_step_interval {b c r₀ : ℕ} (W : Selection X S A (d.comp δ₀) mark z F)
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
    (reg : Matrices f π s e i j Q₀ t) (avoid : Finset P) :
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
  refine finish tr hi hp hval he hpow hm len hl hlm reg (by omega) marks.two hρ sA
    cd' sd' ce (support_weaken se incl) hη norm (fun b e => tame b (off b e))
    (fun b e => cyclo b (off b e)) ?_ avoid
  have wm : w ≤ m := by omega
  refine fields S incl _ (widthMap wm A η) (widthReading wm A η).rangeRestrict_surjective
    (width_lc wm cA cη) (width_supp wm sA (support_weaken sη incl)) ?_
  rw [width_kernel]
  exact inf_le_right
end

#print axioms localLiftInterval
#print axioms mixed_step_interval
#print axioms finish
#print axioms individual_step_interval
end GlobalProof.FF.TameBounds
end
