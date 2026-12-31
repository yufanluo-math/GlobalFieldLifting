module

public import NewProof.TemporaryTrial
public import NewProof.TemporaryJoint

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The first part of the mixed step, on the two actual joint quotients

Here β keeps the full determinant and the high cyclotomic coordinate.
The smaller quotient σ reads only the width matrix and η.
-/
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

theorem step {b c r : ℕ} (W : Selection X S A (d.comp δ₀) mark z F)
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
    Nonempty (Trial W η ε ha w hij π q Y₀) := by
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
  exact trial (A:=matrixPart A δ ε) (δ:=detPart A δ ε) (EJ:=extraPart A δ ε) (β:=β)
    (σ:=σ) (Q:=Q) W ha len hij hb hw hbc hm hi hp s hs hu hz rfl rfl
    (record_det hdet ε) hd (triple_image hi hdet full)
    (A.prod (δ.prod ε)).rangeRestrict_surjective (fun _ => rfl)
    (fun j => se _ (out j) _ (X.τmem _)) he hν (fun _ => rfl) (record_lc cA cd ce)
    (record_sup sA sd (support_weaken se incl)) (record_le A δ wm hη) su (width_kernel wm)
    ar (lit.boundary hχ) dist hmark localFacts presc

#print axioms step
end NewProof.Temporary
end
