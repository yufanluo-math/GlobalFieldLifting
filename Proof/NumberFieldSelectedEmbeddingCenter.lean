module

public import CompletionCutoutResidue
public import SpectralAdicProlongation
public import NumberFieldOriginalEmbeddingLift

@[expose] public section


/-! Extend the choice of prolongation at the prescribed upper prime
to an embedding of the original global normal extension. -/

noncomputable section

namespace LiftingAudit

open _root_.NumberField IsDedekindDomain Algebra
open CompletionCutoutResidue SpectralAdicProlongation

set_option Elab.async false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 300000
set_option quotPrecheck false
set_option hygiene false

variable {K E : Type} [Field K] [NumberField K] [Field E] [Algebra K E] [Normal K E]
  (v : HeightOneSpectrum (𝓞 K))

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "w" => Valuation.valuationSubring (closureValuation K v)
local notation "hw" => comap_closureValuation K v

local instance : Algebra K Ω := IntermediateField.algebra' (R' := K) (separableClosure F (AlgebraicClosure F))
local instance : IsScalarTower K F Ω := IntermediateField.isScalarTower (R := K)
  (separableClosure F (AlgebraicClosure F))

variable (B : IntermediateField K E) [FiniteDimensional K B] [IsGalois K B]
  (P : Ideal.primesOver v.asIdeal (𝓞 B))

/-- A reframed global embedding refers to the original `B` and its
original upper prime. -/
theorem numberFieldSelectedEmbeddingCenter (ι₀ : E →ₐ[K] Ω) :
    ∃ ι : E →ₐ[K] Ω, RingHom.ker (cutoutResidue K v w hw (𝓞 B) B (ι.comp B.val)) = P.1 := by
  let j := ι₀.comp B.val
  obtain ⟨a, ha⟩ := exists_centered_embedding K v w hw (𝓞 B) B j P
  let ι := ι₀.comp (a.liftNormal E).toAlgHom
  have hj : ι.comp B.val = j.comp a.toAlgHom :=
    numberField_original_embedding_lift_restricts B a ι₀
  refine ⟨ι, ?_⟩
  rwa [hj]

#print axioms numberFieldSelectedEmbeddingCenter

end LiftingAudit
