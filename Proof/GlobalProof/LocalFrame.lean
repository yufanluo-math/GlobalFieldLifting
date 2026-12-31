module

public import GlobalProof.LocalFrameAction
public import GlobalProof.LocalFrameTransport

@[expose] public section


/-!
# Local presentations from comparison with completions

No presentation is part of the comparison. The input gives the usual
restriction isomorphism and its compatibility with the field embeddings.
The source local field has a separable closure, including in positive
characteristic.
-/
noncomputable section
namespace GlobalProof.FF
open ValuativeRel GroundTheory.LocalField NewProof.Local LiftingAudit
variable {K : Type} [Field K]

/-- The ordinary local field, its separable closure and comparison at
a fixed prolongation. -/
structure LocalModel (a : Point K) where
  F : Type
  [fieldF : Field F]
  [rel : ValuativeRel F]
  [topology : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  E : Type
  [fieldE : Field E]
  [algebra : Algebra F E]
  [sep : IsSepClosure F E]
  comparison : LocalComparison a F E

attribute [instance] LocalModel.fieldF LocalModel.rel LocalModel.topology LocalModel.localField
  LocalModel.fieldE LocalModel.algebra LocalModel.sep

def HasLocalModels (K : Type) [Field K] : Prop := ∀ a : Point K, Nonempty (LocalModel a)

variable (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
include F₀

namespace LocalComparison
variable {a : Point K} {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
    (C : LocalComparison a F E)

theorem at_marks {φ τ : Gal(E/F)}
    (hφ : unramifiedDegree F E φ = Multiplicative.ofAdd 1)
    (hτ : τ ∈ inertiaGroup F E) (gen : MarkedToralOriginalTameGenerator433 τ) :
    C.e τ ∈ I a ∧ ArithmeticFrobenius a (C.e φ) ∧
      NewProof.Local.Unramified (I a) (C.e φ) ∧
      ∃ P : Presentation (I a) (C.e φ) (C.e τ) (norm a.v), P.W.Normal := by
  let : ValuativeRel E := algebraicValuativeRel F E
  let : TopologicalSpace E := algebraicTopology F E
  let : IsValuativeTopology E := algebraicTopology_isValuativeTopology F E
  let : ValuativeExtension F E := algebraicValuativeRel_valuativeExtension F E
  have hin := C.inertia_iff F₀
  refine ⟨(hin τ).mpr hτ,C.frobenius_of_degree F₀ hφ,C.unramified hin hφ,?_⟩
  have ht : ∃ P : Presentation (inertiaGroup F E) φ τ (norm a.v), P.W.Normal := by
    rw [C.norm_eq]
    exact standard_presentation φ τ hφ hτ gen
  obtain ⟨P,hP⟩ := ht
  exact C.transfer hin P hP

include C in
theorem at_point : ∃ φ τ : D a, τ ∈ I a ∧ ArithmeticFrobenius a φ ∧
    NewProof.Local.Unramified (I a) φ ∧
    ∃ P : Presentation (I a) φ τ (norm a.v), P.W.Normal := by
  let : ValuativeRel E := algebraicValuativeRel F E
  let : TopologicalSpace E := algebraicTopology F E
  let : IsValuativeTopology E := algebraicTopology_isValuativeTopology F E
  let : ValuativeExtension F E := algebraicValuativeRel_valuativeExtension F E
  obtain ⟨φ,τ,hφ,hτ,gen⟩ := MarkedRoot.original_marks (F:=F) (Ω:=E)
  exact ⟨C.e φ,C.e τ,C.at_marks F₀ hφ hτ gen⟩

end LocalComparison

theorem HasLocalModels.frame (h : HasLocalModels K) : Nonempty (Frame K) := by
  have local_data (a : Point K) : ∃ φ τ : D a, τ ∈ I a ∧ ArithmeticFrobenius a φ ∧
      NewProof.Local.Unramified (I a) φ ∧
      ∃ P : Presentation (I a) φ τ (norm a.v), P.W.Normal := by
    obtain ⟨L⟩ := h a
    exact L.comparison.at_point F₀
  choose φ τ ht hf hd P hp using local_data
  exact ⟨finite_residue F₀,φ,τ,ht,hf,hd,P,hp⟩

#print axioms LocalComparison.at_marks
#print axioms HasLocalModels.frame
end GlobalProof.FF
end
