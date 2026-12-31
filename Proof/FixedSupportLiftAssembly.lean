module

public import RestrictedBufferedInflation

@[expose] public section


/-! The final determinant-preserving tower supplies the desired
characteristic-zero lift when its coefficient ring is furnished. -/

noncomputable section

namespace LiftingAudit

open Matrix IsDedekindDomain FunctionFieldRestrictedLocalization

universe u

variable (A K : Type u) [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  {R k kE : Type*} [CommRing R] [TopologicalSpace R] [Field k] [Field kE]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (residue : R →+* kE) (scalarExtension : k →+* kE)
  (barρ : Absolute K →* GL ι k)

def isFinitelyRamifiedLift (ρ : Absolute K →* GL ι R) : Prop :=
  Continuous ρ ∧
    (∃ frame : GL ι kE, ∀ g, GeneralLinearGroup.map residue (ρ g) =
      MulAut.conj frame (GeneralLinearGroup.map scalarExtension (barρ g))) ∧
    ∃ S : Set (HeightOneSpectrum A), S.Finite ∧ ∀ v ∉ S, ∀ w : ValuationSubring (SeparableClosure K),
      w.comap (algebraMap K (SeparableClosure K)) = (v.valuation K).valuationSubring →
      inertia K w ≤ ρ.ker

variable (S : Set (HeightOneSpectrum A))
  (J : Ideal R) [IsAdicComplete J R]
  {V : Type*} {L : V → Type*} [∀ v, Group (L v)]
  (loc : ∀ v, L v →* RestrictedAtPlaces A K S)
  (family : ∀ v, Set (L v →* GL ι R)) (δ : RestrictedAtPlaces A K S →* Rˣ)
  (N b : ℕ)

local notation "Layer" => MarkedBufferedLayer J loc family δ

theorem exists_finitelyRamifiedLift_of_marked_tower
    (hS : S.Finite) (hJ : IsAdic J) (hN : 1 + b ≤ N)
    (residueQuotient : (R ⧸ J ^ 1) →+* kE) (hres : residueQuotient.comp (Ideal.Quotient.mk (J ^ 1)) = residue)
    (seed : Layer (N + 0)) (frame : GL ι kE)
    (hseed : ∀ g, GeneralLinearGroup.map residueQuotient
      (GeneralLinearGroup.map (Ideal.Quotient.factorPow J (show 1 ≤ N + 0 by omega))
        (seed.val (projectAtPlaces A K S g))) =
      MulAut.conj frame (GeneralLinearGroup.map scalarExtension (barρ g)))
    (step : ∀ s (P : Layer (N + s)), ∃ Q : Layer (N + (s + 1)),
      ∀ m (hm : m + b ≤ N + s) (g : RestrictedAtPlaces A K S),
        GeneralLinearGroup.map (Ideal.Quotient.factorPow J (show m ≤ N + (s + 1) by omega)) (Q.val g) =
        GeneralLinearGroup.map (Ideal.Quotient.factorPow J (show m ≤ N + s by omega)) (P.val g)) :
    ∃ ρ : Absolute K →* GL ι R, isFinitelyRamifiedLift A K residue scalarExtension barρ ρ ∧
      ∀ g, GeneralLinearGroup.det (ρ g) = δ (projectAtPlaces A K S g) := by
  obtain ⟨ρ, hcontinuous, hdet, hred, hram⟩ :=
    exists_unramified_inflation_of_marked_tower A K S J loc family δ N b hJ hN seed step
  refine ⟨ρ, ⟨hcontinuous, ⟨frame, ?_⟩, ⟨S, hS, hram⟩⟩, hdet⟩
  intro g
  rw [← hres, GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply, hred]
  exact hseed g

#print axioms exists_finitelyRamifiedLift_of_marked_tower

end LiftingAudit
