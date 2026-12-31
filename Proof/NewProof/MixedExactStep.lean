module

public import NewProof.TemporaryStep
public import NewProof.MixedExactResult

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Assemble both halves of Lemma 8.2 for a single prescribed lift Pₘ.
The only agreement at height two is the one in MarkedValues. -/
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

theorem individual_step {b c r₀ : ℕ} (W : Selection X S A (d.comp δ₀) mark z F)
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
    ExactStep W ρ ha norm s hij (f Q₀) t avoid := by
  have full := (marks.two.full i hi (firstTwo_agree _ A) hρ hdet).1
  have ch : (p:R) ∈ I^w := by
    rw [hi,valuation_mem hp,hval]
    exact_mod_cast he.le
  have frameOK (V : GL ι R) : frame V (t Q₀) ∈ gamma I w := by
    rw [hi]
    exact reg.base hgap V
  obtain ⟨tr⟩ := step W ha len hij hb hw hbc hm hi hp ch u hs hu hz hd cd sd ce se hη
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

#print axioms individual_step
end NewProof.Temporary
end
