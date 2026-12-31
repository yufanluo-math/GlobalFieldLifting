module

public import MarkedBufferedTower
public import FunctionFieldRestrictedLocalization

@[expose] public section


/-! Inflate a checked fixed-support limit to the actual absolute Galois
group, uniformly over all prolongations and with the specified reduction. -/

noncomputable section

namespace LiftingAudit

open Matrix IsDedekindDomain FunctionFieldRestrictedLocalization

universe u

variable (A K : Type u) [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

abbrev PlaceProlongation :=
  Σ v : HeightOneSpectrum A,
    {w : ValuationSubring (SeparableClosure K) //
      w.comap (algebraMap K (SeparableClosure K)) = (v.valuation K).valuationSubring}

variable (S : Set (HeightOneSpectrum A))

abbrev RestrictedAtPlaces :=
  Restricted K (PlaceProlongation A K) (fun v => v.2.val) (Sigma.fst ⁻¹' S)

def projectAtPlaces : Absolute K →ₜ* RestrictedAtPlaces A K S :=
  projection K (PlaceProlongation A K) (fun v => v.2.val) (Sigma.fst ⁻¹' S)

variable {R : Type*} [CommRing R] [TopologicalSpace R]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [TopologicalSpace R] in
theorem inflateAtPlaces_unramified
    (r : RestrictedAtPlaces A K S →* GL ι R) {v : HeightOneSpectrum A} (hv : v ∉ S)
    (w : ValuationSubring (SeparableClosure K))
    (hw : w.comap (algebraMap K (SeparableClosure K)) = (v.valuation K).valuationSubring) :
    inertia K w ≤ (r.comp (projectAtPlaces A K S).toMonoidHom).ker := by
  intro x hx
  have h := projection_inertia K (PlaceProlongation A K) (fun v => v.2.val)
    (Sigma.fst ⁻¹' S) ⟨v, ⟨w, hw⟩⟩ hv hx
  change r (projectAtPlaces A K S x) = 1
  rw [show projectAtPlaces A K S x = 1 from h, map_one]

variable (J : Ideal R) [IsAdicComplete J R]
  {V : Type*} {L : V → Type*} [∀ v, Group (L v)]
  (loc : ∀ v, L v →* RestrictedAtPlaces A K S)
  (family : ∀ v, Set (L v →* GL ι R)) (δ : RestrictedAtPlaces A K S →* Rˣ)
  (N b : ℕ)

local notation "Layer" => MarkedBufferedLayer J loc family δ

theorem exists_unramified_inflation_of_marked_tower (hJ : IsAdic J) (hN : 1 + b ≤ N)
    (seed : Layer (N + 0))
    (step : ∀ s (P : Layer (N + s)), ∃ Q : Layer (N + (s + 1)),
      ∀ m (hm : m + b ≤ N + s) (g : RestrictedAtPlaces A K S),
        GeneralLinearGroup.map (Ideal.Quotient.factorPow J (show m ≤ N + (s + 1) by omega)) (Q.val g) =
        GeneralLinearGroup.map (Ideal.Quotient.factorPow J (show m ≤ N + s by omega)) (P.val g)) :
    ∃ r : Absolute K →* GL ι R, Continuous r ∧
      (∀ g, GeneralLinearGroup.det (r g) = δ (projectAtPlaces A K S g)) ∧
      (∀ g, GeneralLinearGroup.map (Ideal.Quotient.mk (J ^ 1)) (r g) =
        GeneralLinearGroup.map (Ideal.Quotient.factorPow J (show 1 ≤ N + 0 by omega))
          (seed.val (projectAtPlaces A K S g))) ∧
      ∀ v ∉ S, ∀ w : ValuationSubring (SeparableClosure K),
        w.comap (algebraMap K (SeparableClosure K)) = (v.valuation K).valuationSubring →
        inertia K w ≤ r.ker := by
  obtain ⟨f, hf, hdet, hred, _⟩ :=
    exists_markedBufferedAdicRepresentation J loc family δ N b hJ seed step
  let q := projectAtPlaces A K S
  exact ⟨f.comp q.toMonoidHom, hf.comp q.continuous, fun g => hdet (q g),
    fun g => hred 1 hN (q g), fun v hv w hw => inflateAtPlaces_unramified A K S f hv w hw⟩

#print axioms inflateAtPlaces_unramified
#print axioms exists_unramified_inflation_of_marked_tower

end LiftingAudit
