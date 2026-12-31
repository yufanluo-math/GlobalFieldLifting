module

public import GlobalProof.LocalClosureModel
public import GlobalProof.CompletionBaseCompare
public import GlobalProof.LocalFrameNormalized

@[expose] public section


/-!
# Completion comparison at every prolongation

All maps use the chosen decomposition group in the global algebraic
closure. A single embedding into the local algebraic closure witnesses
the comparison with every element of the local separable closure.
-/
noncomputable section
namespace GlobalProof.FF
open GroundTheory.LocalField ValuativeRel
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K

namespace LocalClosure
theorem bijective_dense {F L : Type} [NontriviallyNormedField F] [NormedField L]
    [Algebra K F] [Algebra K L] [NormedAlgebra F L] [IsScalarTower K F L] [IsAlgClosure F L]
    [CompactSpace Gal(L/F)] (a : Point K) (B : Ω →ₐ[K] L)
    (hB : ∀ x : Ω, x ∈ a.w ↔ ‖B x‖ ≤ 1)
    (hisom : ∀ (g : Gal(L/F)) (z : L), ‖g z‖ = ‖z‖)
    (hd : DenseRange (algebraMap K F)) :
    Function.Bijective (restrictToDecomposition a B hB hisom) := by
  constructor
  · intro g h he
    apply CompletionBase.agree_of_dense hd B hisom
    intro x
    rw [← restrict_apply a B hB hisom g,← restrict_apply a B hB hisom h,he]
  · intro d
    obtain ⟨g,hg⟩ := CompletionBase.extend_of_dense hd B d.val (stable a B hB d)
    refine ⟨g,Subtype.ext (AlgEquiv.ext fun x => ?_)⟩
    apply B.injective
    exact (restrict_apply a B hB hisom g x).trans (hg x)

set_option maxHeartbeats 900000 in
def model (a : Point K) (H : CompletionBase a.v) : LocalModel a := by
  let := normedField H.F
  let := normedField_isUltrametricDist H.F
  let := normedField_completeSpace H.F
  let := H.i.toAlgebra
  let := spectralNorm.normedField H.F (AlgebraicClosure H.F)
  let := spectralNorm.normedAlgebra H.F (AlgebraicClosure H.F)
  let : CompactSpace Gal(AlgebraicClosure H.F/H.F) := ag_compact H.F
  let B := (spectral_embedding a H).choose
  have hB := (spectral_embedding a H).choose_spec
  have hσ (g : Gal(AlgebraicClosure H.F/H.F)) (x : AlgebraicClosure H.F) :
      ‖g x‖ = ‖x‖ := (spectralNorm_eq_of_equiv g x).symm
  have hd : DenseRange (algebraMap K H.F) := H.dense
  exact modelOfRestriction a H B.toRingHom (restrictToDecomposition a B hB hσ)
    (restrict_continuous a B hB hσ) (bijective_dense a B hB hσ hd)
    (restrict_apply a B hB hσ)

end LocalClosure

variable (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
include F₀

/-- The actual completion, with a chosen prolongation-compatible embedding
of the global algebraic closure into the local algebraic closure. -/
def actualModel (a : Point K) : LocalModel a :=
  LocalClosure.model a (CompletionBase.atPrime F₀ a.v)

theorem hasLocalModels : HasLocalModels K :=
  fun a => ⟨actualModel F₀ a⟩

theorem frame_exists : Nonempty (Frame K) :=
  (hasLocalModels F₀).frame F₀

theorem normalized_frame_exists {p : ℕ} [Fact p.Prime] (c : Cross K p)
    (r : NewProof.Selmer.Number.RootSequence Ω p) :
    ∃ (L : ∀ a : Point K, LocalModel a) (M : Frame K),
      ∀ a, (L a).comparison.Normalized r (M.τ a) := by
  exact ⟨actualModel F₀,normalizedFrame F₀ c (actualModel F₀) r⟩

#print axioms LocalClosure.bijective_dense
#print axioms LocalClosure.model
#print axioms actualModel
#print axioms hasLocalModels
#print axioms frame_exists
#print axioms normalized_frame_exists
end GlobalProof.FF
end
