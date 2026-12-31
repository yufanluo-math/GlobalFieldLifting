module

public import ActualAdicUnramifiedQuotient
public import NativeProcyclicSection
public import FramedEliminationWindow
public import FunctionFieldConstantProcyclic

@[expose] public section


noncomputable section

open IsDedekindDomain IsLocalRing
open scoped MatrixGroups

namespace LiftingAudit.ActualAdicWindowSeed

open Matrix RegularFrobenius RegularEliminationParameters FramedEliminationWindow
open ActualAdicUnramifiedQuotient SpectralAdicProlongation NativeProcyclicSection
open CompletionCutoutResidue

variable {A : Type} [CommRing A] [IsDedekindDomain A]
variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
variable (v : HeightOneSpectrum A) [Fintype (ResidueField (v.adicCompletionIntegers K))]

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "G" => Gal(Ω/F)
local notation "k" => ResidueField (v.adicCompletionIntegers K)
local notation "Gk" => Gal(SeparableClosure k/k)
local notation "w" => Valuation.valuationSubring (closureValuation K v)
local notation "Frob" => FunctionFieldConstantFrobenius.arithmeticFrobenius k

local instance : Algebra k (ResidueField w) :=
  (baseResidueMap K v w (comap_closureValuation K v)).toAlgebra

/-- The actual local unramified quotient admits its continuous
    section through the already specified arithmetic Frobenius lift. -/
theorem section_through_frobenius (φ : G) (hφ : residueQuotient K v φ = Frob) :
    ∃ sec : Gk →* G, Continuous sec ∧ sec Frob = φ ∧
      ∀ g, residueQuotient K v (sec g) = g :=
  exists_section (residueQuotient K v) (residueQuotient_continuous K v) Frob
    (FunctionFieldConstantProcyclic.isZHatGenerator k) φ hφ

/-- The pointwise arithmetic residue action marks the same Frobenius
    in the actual unramified quotient. -/
theorem quotient_frobenius_of_residue_power (φ : G)
    (hφ : ∀ y : ResidueField w, toDecomposition K v φ • y = y ^ Nat.card k) :
    residueQuotient K v φ = Frob := by
  apply AlgEquiv.ext
  intro y
  have h := residueQuotient_apply K v φ ((residueEquiv K v).symm y)
  rw [AlgEquiv.apply_symm_apply, hφ, map_pow, AlgEquiv.apply_symm_apply,
    Nat.card_eq_fintype_card] at h
  simpa only [FunctionFieldConstantFrobenius.arithmeticFrobenius,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic] using h

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
variable [TopologicalSpace (GL I R)] [IsTopologicalGroup (GL I R)]
  [CompactSpace (GL I R)] [T2Space (GL I R)] [TotallyDisconnectedSpace (GL I R)]
variable {π : R} {m d s : ℕ} {i j : I}
variable {frame : SpecialLinearGroup I R} {Xred : GL I (DVRMod π m)}

/-- The actual unramified seed is realized by a continuous
    representation of the absolute Galois group of the completion,
    at the specified actual arithmetic Frobenius lift. -/
theorem realize_unramified_seed
    (b : Parameters π m d s i j (Fintype.card k) frame Xred)
    (φ : G) (hφ : residueQuotient K v φ = Frob) :
    ∃ ρ : G →* GL I R, Continuous ρ ∧ ρ φ = b.frobenius ∧
      ∀ τ, toDecomposition K v τ ∈ ValuationSubring.inertiaSubgroup F w → ρ τ = 1 := by
  obtain ⟨s, hs, hsFrob, _⟩ := exists_section
    (MonoidHom.fst Gk (GL I R)) continuous_fst Frob
    (FunctionFieldConstantProcyclic.isZHatGenerator k) (Frob, b.frobenius) rfl
  let f := (MonoidHom.snd Gk (GL I R)).comp s
  let ρ := f.comp (residueQuotient K v)
  refine ⟨ρ, (continuous_snd.comp hs).comp (residueQuotient_continuous K v), ?_, ?_⟩
  · change (s (residueQuotient K v φ)).2 = b.frobenius
    rw [hφ, hsFrob]
  · intro τ hτ
    change f (residueQuotient K v τ) = 1
    rw [(residueQuotient_eq_one_iff K v τ).mpr hτ, map_one]

#print axioms section_through_frobenius
#print axioms quotient_frobenius_of_residue_power
#print axioms realize_unramified_seed

end LiftingAudit.ActualAdicWindowSeed
