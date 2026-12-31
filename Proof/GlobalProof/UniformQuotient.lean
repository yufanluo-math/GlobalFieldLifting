module

public import GlobalProof.QuotientResults
public import GlobalProof.Cross

@[expose] public section


/-!
# Finite and integral representations of the actual ramification quotient
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Graded IsLocalRing
open scoped MatrixGroups Padic
open NewProof.Number (Norm)
open LiftingAudit
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 210000

variable {K : Type} [Field K] {M : Frame K} {S : Finset (FinPrime K)}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K

variable {p n w a₀ N : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [TopologicalSpace R] {π : R}
    {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) (ResidueField R)}
    {χ : Gal(AlgebraicClosure K/K) →* Rˣ}
local notation "𝔪" => maximalIdeal R


def HeightOnQuotient (p : ℕ) [Fact p.Prime] (M : Frame K) (π : R)
    (ρ : Γ →* GL (Fin n) (ResidueField R)) (χ : Γ →* Rˣ) (w a₀ N : ℕ) : Prop :=
    ∃ (S : Finset (FinPrime K)) (P : (Y).group S →* GL (Fin n) (trunc 𝔪 N)),
      S.Nonempty ∧ M.sites.Supported S ρ ∧ M.sites.Supported S χ ∧
      IsLocallyConstant P ∧
      Approximation p M π ρ χ.range.subtype χ.rangeRestrict w a₀ S (P.comp ((Y).proj S))

structure FiniteApproximations (p : ℕ) [Fact p.Prime] (M : Frame K) (π : R)
    (ρ : Γ →* GL (Fin n) (ResidueField R)) (χ : Γ →* Rˣ) : Prop where
  residual : IsLocallyConstant ρ
  continuous : IsLocallyConstant χ
  finite : Finite χ.range
  det : ∀ g, Units.map (residue R).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ g)
  approximations : ∀ w : ℕ, 1 ≤ w → ∀ s e : ℕ, ∀ Q : ℤ_[p]ˣ, e ∣ s →
    Norm ρ χ Q s e → w + e ≤ s →
    ∃ a₀, max w (AuxTame.depth s w) ≤ a₀ ∧ ∃ N₀, ∀ N ≥ N₀, HeightOnQuotient p M π ρ χ w a₀ N


theorem uniform_iff :
    Uniform p M π ρ χ ↔ FiniteApproximations p M π ρ χ := by
  constructor
  · intro u
    refine ⟨u.residual,u.continuous,u.finite,u.det,?_⟩
    intro w hw s e Q dv norm size
    obtain ⟨a,ha,N,hN⟩ := u.approximations w hw s e Q dv norm size
    exact ⟨a,ha,N,fun m hm => at_height_iff.mp (hN m hm)⟩
  · intro u
    refine ⟨u.residual,u.continuous,u.finite,u.det,?_⟩
    intro w hw s e Q dv norm size
    obtain ⟨a,ha,N,hN⟩ := u.approximations w hw s e Q dv norm size
    exact ⟨a,ha,N,fun m hm => at_height_iff.mpr (hN m hm)⟩

def OnQuotient (M : Frame K) (ρ : Γ →* GL (Fin n) (ResidueField R)) (χ : Γ →* Rˣ) : Prop :=
    ∃ (S : Finset (FinPrime K)) (U : (Y).group S →* GL (Fin n) R),
      S.Nonempty ∧ M.sites.Supported S ρ ∧ M.sites.Supported S χ ∧ Continuous U ∧
      (∀ g, GeneralLinearGroup.det (U ((Y).proj S g)) = χ g) ∧
      (∀ g, GeneralLinearGroup.map (residue R) (U ((Y).proj S g)) = ρ g)
#print axioms uniform_iff
end GlobalProof.FF
end
