module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The local-field structure for a finite extension of the p-adics
-/
noncomputable section
namespace NewProof.Framed
open ValuativeRel
open scoped Padic

theorem local_structure (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F]
    [Module.Finite ℚ_[p] F] :
    ∃ (_ : ValuativeRel F) (_ : TopologicalSpace F), IsNonarchimedeanLocalField F := by
  let : NontriviallyNormedField F := spectralNorm.nontriviallyNormedField ℚ_[p] F
  let : NormedSpace ℚ_[p] F := spectralNorm.normedSpace ℚ_[p] F
  let : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  let : IsUltrametricDist F :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
      (isNonarchimedean_spectralNorm (K := ℚ_[p]) (L := F))
  let : ValuativeRel F := ValuativeRel.ofValuation (NormedField.valuation (K := F))
  have hc : (NormedField.valuation (K := F)).Compatible := Valuation.Compatible.ofValuation _
  refine ⟨inferInstance,inferInstance,?_⟩
  refine { toIsValuativeTopology := ?_, toLocallyCompactSpace := inferInstance, toIsNontrivial := ?_ }
  · exact IsValuativeTopology.of_mem_nhds_zero_iff_vle (NormedField.valuation (K := F))
      (fun {s} => (NormedField.toValued (K := F)).is_topological_valuation s)
  · rw [isNontrivial_iff_isNontrivial (NormedField.valuation (K := F))]
    infer_instance

#print axioms local_structure
end NewProof.Framed
