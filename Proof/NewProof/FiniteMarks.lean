module

public import NewProof.FiniteOriginal
public import NewProof.MixedAnchor

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Uniformity at the marked primes. Only their inertia is fixed.
The diagonal Frobenius matrices are allowed to vary with the height. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Local IsLocalRing
open NumberField GroundTheory.ProfCoh NewProof.Selmer.Number NewProof.Mixed NewProof.Graded
open scoped Padic Classical
set_option maxRecDepth 5800
set_option maxHeartbeats 3800000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p r h w : ℕ} {ι R D : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {π : R}
    {S : Finset (FinPlace K)} {Sa : Finset (Local.Place K)}
    {M : Orientation K} {j : ∀ v : FinPlace K, FinEmbedding Ω v}
    {l : ∀ w : InfinitePlace K, InfEmbedding Ω w}

variable [CharZero R] [T2Space R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] [Nonempty ι]
local notation "X₀" => M.sites Ω
local notation "κ" => ResidueField R
local notation "𝔪" => maximalIdeal R
local notation "γ" => Fintype.card ι ^ 2 - 1

variable {S₀ : Finset (Local.Place K)} {P₀ : Gal(Ω/K) →* GL ι (trunc (maximalIdeal R) h)}
    {δ : Gal(Ω/K) →* Rˣ} {mark : ι → Branch K Ω} {z : Rˣ}
    {b : Branch K Ω}

variable [Fact p.Prime] [CharP (ResidueField R) p] [Module (ZMod p) (R ⧸ maximalIdeal R)]
    {ρ : Gal(Ω/K) →* GL ι (ResidueField R)} {hh : 2 ≤ h}
    (Z : Anchor (M.sites Ω) Sa S₀ p π hh ρ δ P₀ mark z (PadicTag M p π))
    {N : ℕ} {P : Gal(Ω/K) →* GL ι (trunc (maximalIdeal R) N)}

omit [DecidableEq ι] [Nonempty ι] [Fact p.Prime] in
theorem away_rank (hs : ContainsRequired p Sa) (v : Local.Place K) (ho : v ∉ Sa)
    (plus minus : InfinitePlace K → ℕ) :
    (kind p plus minus v).rank γ = γ := by
  cases v with
  | inl v =>
    rw [kind_away plus minus _ (show ¬ Above p v from fun hv => ho (hs.1 _ hv))]
    rfl
  | inr v => exact (ho (hs.2 v)).elim

include Z in
theorem marked_uniform (D : M.Presentations p) (hs : ContainsRequired p Sa)
    (hp : Irreducible π) (hi : IsAdic 𝔪) (w : ℕ) :
    ∃ u, ∀ l : ι, ∀ (σ : (M.sites Ω).decomp (mark l) →* GL ι R),
      Continuous σ → (∀ g, GeneralLinearGroup.map (residue R) (σ g) = ρ g) →
      DiagonalTarget (M.sites Ω) (mark l) 𝔪 l z σ →
      ∃ d ≤ u, Nonempty (Family π w d γ σ) := by
  choose d _ F using fun l => Orientation.marked_family D hs (mark l) (Z.out l) hp hi w l z
  obtain ⟨u,hu⟩ := Finite.exists_le d
  refine ⟨u,?_⟩
  intro l σ hc hr ht
  exact ⟨d l,hu l,F l σ hc (fun g hg => (hr g).trans (Z.residual _ (Z.out l) g hg)) ht⟩

#print axioms marked_uniform
end NewProof.Number
end
