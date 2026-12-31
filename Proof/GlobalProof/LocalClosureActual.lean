module

public import GlobalProof.LocalClosureCompletion

@[expose] public section


/-!
# Properties of the concrete completion comparison

These identities allow a statement of global duality to use the exact
completion chosen in `actualModel`. In particular the stabilizer and
the map from local to global automorphisms use the very same embedding.
-/
noncomputable section
namespace GlobalProof.FF
open ValuativeRel GroundTheory.LocalField LocalClosure
variable {K : Type} [Field K] (F₀ : Type) [Field F₀] [Finite F₀]
    [Algebra (RatFunc F₀) K] [FunctionField F₀ K] (a : Point K)
local notation "Ω" => AlgebraicClosure K
local notation "H" => CompletionBase.atPrime F₀ a.v
local notation "A" => actualModel F₀ a
set_option maxHeartbeats 1200000

def actualEmbedding : K →+* (A).F := (H).i

theorem actualModel_dense : DenseRange (actualEmbedding F₀ a) := (H).dense

theorem actualModel_comap :
    (ValuativeRel.valuation (A).F).valuationSubring.comap (actualEmbedding F₀ a) = a.v.val :=
  (H).comap

theorem actualModel_residue (x : a.v.val) (y : 𝒪[(A).F])
    (h : (y : (A).F) = actualEmbedding F₀ a (x : K)) :
    (A).comparison.residue (IsLocalRing.residue a.v.val x) = IsLocalRing.residue 𝒪[(A).F] y :=
  (H).compatible x y h

theorem actualModel_commutes (x : K) :
    (A).comparison.B (algebraMap K Ω x) = algebraMap (A).F (AlgebraicClosure (A).F) (actualEmbedding F₀ a x) := by
  let := (H).i.toAlgebra
  exact (spectral_embedding a H).choose.commutes x

theorem actualModel_valuation (x : Ω) :
    letI := normedField (A).F
    letI := normedField_isUltrametricDist (A).F
    letI := normedField_completeSpace (A).F
    letI := spectralNorm.normedField (A).F (AlgebraicClosure (A).F)
    x ∈ a.w ↔ ‖(A).comparison.B x‖ ≤ 1 :=
  (spectral_embedding a H).choose_spec x

theorem actualModel_separable (x : Ω) (hx : IsSeparable K x) :
    ∃ y : (A).E, (A).comparison.B x = (A).comparison.j y := by
  let := (H).i.toAlgebra
  let B := (spectral_embedding a H).choose
  have hy : B x ∈ LocalClosure.Sep (H).F := mem_separableClosure_iff.mpr
    (IsSeparable.tower_top (H).F (IsSeparable.map B B.injective hx))
  exact ⟨(⟨B x,hy⟩ : LocalClosure.Sep (H).F),rfl⟩

theorem actualModel_action (g : Gal((A).E/(A).F)) (x : Ω) :
    (A).comparison.B (((A).comparison.e g).val x) = (restriction (A).F).symm g ((A).comparison.B x) := by
  let := normedField (H).F
  let := normedField_isUltrametricDist (H).F
  let := normedField_completeSpace (H).F
  let := (H).i.toAlgebra
  let := spectralNorm.normedField (H).F (AlgebraicClosure (H).F)
  let B := (spectral_embedding a H).choose
  have hB := (spectral_embedding a H).choose_spec
  have hσ (s : Gal(AlgebraicClosure (H).F/(H).F)) (z : AlgebraicClosure (H).F) :
      ‖s z‖ = ‖z‖ := (spectralNorm_eq_of_equiv s z).symm
  exact restrict_apply a B hB hσ ((restriction (H).F).symm g) x

#print axioms actualModel_dense
#print axioms actualModel_comap
#print axioms actualModel_residue
#print axioms actualModel_commutes
#print axioms actualModel_valuation
#print axioms actualModel_separable
#print axioms actualModel_action
end GlobalProof.FF
end
