module

public import NewProof.TemporaryStep
public import NewProof.MixedFinite

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Uniform preparation for the finite mixed iteration

The arithmetic and coefficient inputs are independent of the current
height, enlarged support, and choice of the old integral centers.
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded Inertia Diagonal Mixed IsDiscreteValuationRing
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

theorem prepare (Z : Anchor X Sa S₀ p π hh ρ (d.comp δ₀) P₀ mark z F)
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
    (reg : RegularMatrices f π s e i j Q₀ t) :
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
theorem iterate {r' : ℕ} (Z : Anchor X Sa S₀ p π hh ρ (d.comp δ₀) P₀ mark z F)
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
    (reg : RegularMatrices f π s e i j Q₀ t) (avoid : Finset P) :
    ∃ (S : Finset P) (C : G →* GL ι (trunc I N)),
      Stage X S₀ S C ρ (d.comp δ₀) P₀ hh mark z (Z.tracked norm s hij (f Q₀) t) ∧
      (∀ v ∈ S, v ∉ S₀ → v ∉ avoid) ∧ X.Supported S δ₀ ∧
      (∀ {Y : Type} [Group Y] (χ : G →* Y), X.Supported Sa χ →
        (joint ρ (d.comp δ₀) χ).map C = gamma (layerIdeal I N) 1) :=
  Z.iterate hd hπ hp he hpow hstart hN hL hLN reg ce se hη cη sη norm tame cyclo fields
    (prepare Z hij hb hw hbc hstart hπ hp he hgap u hu hz hz' hd
      ce se hη cη sη norm tame hn lit fields target reg) avoid

#print axioms prepare
#print axioms iterate
end NewProof.Temporary
end
