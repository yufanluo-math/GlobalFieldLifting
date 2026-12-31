module

public import ActualAdicWindowSeed
public import KummerUnitInertia

@[expose] public section


noncomputable section

open IsDedekindDomain IsLocalRing

namespace LiftingAudit.ActualAdicPrimeToResidueRoots

open ActualAdicUnramifiedQuotient SpectralAdicProlongation
open ActualAdicWindowSeed CompletionCutoutResidue

variable {A : Type} [CommRing A] [IsDedekindDomain A]
variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
variable (v : HeightOneSpectrum A) [Fintype (ResidueField (v.adicCompletionIntegers K))]

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "G" => Gal(Ω/F)
local notation "k" => ResidueField (v.adicCompletionIntegers K)
local notation "w" => Valuation.valuationSubring (closureValuation K v)
local notation "κ" => ResidueField w
local notation "Frob" => FunctionFieldConstantFrobenius.arithmeticFrobenius k
local notation "I₀" => MonoidHom.ker (residueQuotient K v)

local instance : Algebra k κ :=
  (baseResidueMap K v w (comap_closureValuation K v)).toAlgebra

theorem residue_power_of_quotient_frobenius (φ : G)
    (hφ : residueQuotient K v φ = Frob) (y : κ) :
    toDecomposition K v φ • y = y ^ Fintype.card k := by
  apply (residueEquiv K v).injective
  rw [← residueQuotient_apply, hφ, map_pow]
  simp [FunctionFieldConstantFrobenius.arithmeticFrobenius]

/-- Inertia fixes every prime-to-residue-characteristic root of unity
    in the actual local separable closure. -/
theorem inertia_fixes_root_of_unity (τ : I₀) (n : ℕ) (hn : (n : κ) ≠ 0)
    (ξ : Ω) (hξ : ξ^n = 1) : τ.val ξ = ξ := by
  exact valuationInertia_fixes_unit_kummer_root w n hn (1 : F) ξ (by simp)
    (by simpa using hξ) (toDecomposition K v τ.val)
    ((residueQuotient_eq_one_iff K v τ.val).mp (MonoidHom.mem_ker.mp τ.property))

/-- Actual arithmetic Frobenius raises each prime-to-residue-
    characteristic root of unity to the actual residue cardinality. -/
theorem frobenius_acts_on_root_of_unity (φ : G) (hφ : residueQuotient K v φ = Frob)
    (n : ℕ) (hn : (n : κ) ≠ 0) (ξ : Ω) (hξ : ξ^n = 1) :
    φ ξ = ξ ^ Fintype.card k := by
  have hn' : n ≠ 0 := fun h => hn (by simp [h])
  let W := w
  have hval : W.valuation ξ = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hn').mp
    rw [← map_pow, hξ, map_one]
  let z : w := ⟨ξ, W.mem_of_valuation_le_one ξ hval.le⟩
  have hz : IsUnit z := (W.valuation_eq_one_iff z).mpr hval
  have hpow : z ^ n = 1 := Subtype.ext hξ
  have hφz : (toDecomposition K v φ • z) ^ n = (z^Fintype.card k)^n := by
    rw [← smul_pow', hpow, smul_one, ← pow_mul, mul_comm, pow_mul, hpow, one_pow]
  have hres : residue w (toDecomposition K v φ • z) = residue w (z^Fintype.card k) := by
    rw [IsLocalRing.ResidueField.residue_smul, map_pow, residue_power_of_quotient_frobenius K v φ hφ]
  exact congrArg Subtype.val (eq_of_residue_eq_of_unit_powers_eq n hn
    (hz.pow _) hφz hres)

#print axioms residue_power_of_quotient_frobenius
#print axioms inertia_fixes_root_of_unity
#print axioms frobenius_acts_on_root_of_unity

end LiftingAudit.ActualAdicPrimeToResidueRoots
