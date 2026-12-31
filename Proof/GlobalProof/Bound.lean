module

public import GlobalProof.Families
public import GlobalProof.Regular

@[expose] public section


/-!
# A depth bound independent of all subsequent auxiliary primes
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open scoped Padic
set_option maxHeartbeats 3800000
variable {p r h w : ℕ} {ι R : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {π : R}
    {Sa : Finset (FinPrime K)} {M : Frame K}
variable [CharZero R] [T2Space R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] [Nonempty ι]
local notation "X₀" => M.sites
local notation "κ" => ResidueField R
local notation "𝔪" => maximalIdeal R
local notation "γ" => Fintype.card ι ^ 2 - 1

variable {S₀ : Finset (FinPrime K)} {P₀ : Gal(AlgebraicClosure K/K) →* GL ι (trunc (maximalIdeal R) h)}
    {δ : Gal(AlgebraicClosure K/K) →* Rˣ} {mark : ι → GlobalProof.FF.Branch K} {z : Rˣ}
    {b : GlobalProof.FF.Branch K}

variable [Fact p.Prime] [CharP (ResidueField R) p] [Module (ZMod p) (R ⧸ maximalIdeal R)]
    {ρ : Gal(AlgebraicClosure K/K) →* GL ι (ResidueField R)} {hh : 2 ≤ h}
    (Z : Anchor M.sites Sa S₀ p π hh ρ δ P₀ mark z (fun _ _ => True))
    {N : ℕ} {P : Gal(AlgebraicClosure K/K) →* GL ι (trunc (maximalIdeal R) N)}

open LiftingAudit
variable [Algebra ℤ_[p] R] {i j' : ι} {s e : ℕ} {Q : ℤ_[p]}
    {t : ℤ_[p] → SpecialLinearGroup ι R}

theorem uniform_depth (c : Cross K p) (hp : Irreducible π) (hi : IsAdic 𝔪)
    (hw : 0 < w) (hd : w ≤ s-e) (hij : i ≠ j')
    (reg : RegularMatrices (algebraMap ℤ_[p] R) π s e i j' Q t) :
    ∃ (a₀ : ℕ), max w (AuxTame.depth s w) ≤ a₀ ∧
      ∀ b : GlobalProof.FF.Branch K, ∀ σ : M.sites.decomp b →* GL ι R,
        Continuous σ → (∀ g, GeneralLinearGroup.map (residue R) (σ g) = ρ g) →
        MarkedAt M.sites b 𝔪 mark z σ →
        Z.tracked norm s hij (algebraMap ℤ_[p] R Q) t b σ →
        ∃ d ≤ a₀, Nonempty (Family π w d γ σ) := by
  have he : principalAdicIdeal π = 𝔪 := hp.maximalIdeal_eq.symm
  let : IsAdicComplete (principalAdicIdeal π) R := he.symm ▸ ‹IsAdicComplete 𝔪 R›
  have ad : IsAdic (principalAdicIdeal π) := he.symm ▸ hi
  obtain ⟨u,F⟩ := originals_uniform Z.chosen hp hi w
  obtain ⟨u',F'⟩ := marked_uniform Z c hp hi w
  let a₀ := max (max u u') (max w (AuxTame.depth s w))
  refine ⟨a₀,le_max_right _ _,?_⟩
  intro b σ hc hρ hg hist
  rcases hist with ⟨l,rfl⟩ | old | ⟨_,T,hr⟩
  · obtain ⟨d,h',H⟩ := F' l σ hc hρ (hg l rfl).2
    exact ⟨d,h'.trans ((le_max_right _ _).trans (le_max_left _ _)),H⟩
  · obtain ⟨d,h',H⟩ := F b σ old
    exact ⟨d,h'.trans ((le_max_left _ _).trans (le_max_left _ _)),H⟩
  · exact ⟨AuxTame.depth s w,(le_max_right _ _).trans (le_max_right _ _),
      regular_family b hp ad hw hd hij reg T σ hc hr⟩

#print axioms uniform_depth
end GlobalProof.FF
end
