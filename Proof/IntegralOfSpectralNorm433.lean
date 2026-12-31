module

public import UltrametricIntegralRing433
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

/-- Elements of spectral norm at most one are integral over the actual
unit-ball ring of the base field. The coefficients of the monic minimal
polynomial lie in that ring. -/
theorem isIntegral_over_unitBall_of_spectralNorm_le_one433
    (K L : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x : L)
    (hx : spectralNorm K L x ≤ 1) :
    let O := ultrametricIntegralRing433 K
    letI : Algebra O L := ((algebraMap K L).comp O.subtype).toAlgebra
    IsIntegral O x := by
  let O := ultrametricIntegralRing433 K
  let : Algebra O L := ((algebraMap K L).comp O.subtype).toAlgebra
  let : IsScalarTower O K L := IsScalarTower.of_algebraMap_eq' rfl
  have inK : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hm := minpoly.monic inK
  have hs : spectralValue (minpoly K x) ≤ 1 := hx
  have hc (n : ℕ) : ‖(minpoly K x).coeff n‖ ≤ 1 := (spectralValue_le_one_iff hm).1 hs n
  have hl : minpoly K x ∈ Polynomial.lifts (algebraMap O K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, _, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap K, hq]
  exact minpoly.aeval _ _

#print axioms isIntegral_over_unitBall_of_spectralNorm_le_one433

end LiftingCharZero.PadicFixedDeterminant
