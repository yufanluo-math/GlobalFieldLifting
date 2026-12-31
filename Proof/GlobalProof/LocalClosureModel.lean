module

public import GlobalProof.LocalClosure
public import GlobalProof.LocalClosureEmbedding
public import GlobalProof.LocalFrame
public import GlobalProof.CompletionBase

@[expose] public section


/-!
# Comparison from the restriction map on algebraic closures

The local model uses the separable closure inside the algebraic closure
of a completion. All field actions are compared inside that algebraic
closure. The norm is the spectral norm extending the completion norm.
-/
noncomputable section
namespace GlobalProof.FF.LocalClosure
open GroundTheory.LocalField ValuativeRel
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K

def modelOfRestriction (a : Point K) (H : CompletionBase a.v)
    (B : Ω →+* AlgebraicClosure H.F)
    (ρ : Gal(AlgebraicClosure H.F/H.F) →* D a)
    (hc : Continuous ρ) (hb : Function.Bijective ρ)
    (he : ∀ g x, B ((ρ g).val x) = g (B x)) :
    LocalModel a := by
  let q := MulEquiv.ofBijective ρ hb
  let e := (restriction H.F).symm.trans q
  have h : Continuous e := hc.comp (extension_continuous H.F)
  refine { F := H.F
           E := Sep H.F
           comparison := {
              e := e
              he := h
              residue := H.residue
              B := B
              j := (Sep H.F).val
              comm := ?_ } }
  intro g x y hxy
  change B ((ρ ((restriction H.F).symm g)).val x) = _
  rw [he,hxy]
  exact extension_apply H.F g y

theorem norm_iff (a : Point K) (H : CompletionBase a.v) (x : K) :
    letI := normedField H.F
    x ∈ a.v.val ↔ ‖H.i x‖ ≤ 1 := by
  let := normedField H.F
  have h : x ∈ a.v.val ↔ H.i x ∈ (ValuativeRel.valuation H.F).valuationSubring :=
    H.comap ▸ ValuationSubring.mem_comap
  rw [h,Valuation.mem_valuationSubring_iff]
  rw [← norm_one (α:=H.F),normedField_norm_le_norm_iff,(ValuativeRel.valuation H.F).vle_iff_le,
    map_one]

theorem spectral_embedding (a : Point K) (H : CompletionBase a.v) :
    letI := normedField H.F
    letI := normedField_isUltrametricDist H.F
    letI := normedField_completeSpace H.F
    letI := H.i.toAlgebra
    letI := spectralNorm.normedField H.F (AlgebraicClosure H.F)
    ∃ B : Ω →ₐ[K] AlgebraicClosure H.F, ∀ x : Ω, x ∈ a.w ↔ ‖B x‖ ≤ 1 := by
  let := normedField H.F
  let := normedField_isUltrametricDist H.F
  let := normedField_completeSpace H.F
  let := H.i.toAlgebra
  let := spectralNorm.normedField H.F (AlgebraicClosure H.F)
  apply choose_embedding
  · exact isNonarchimedean_spectralNorm (K:=H.F) (L:=AlgebraicClosure H.F)
  · intro x
    change x ∈ a.v.val ↔ spectralNorm H.F (AlgebraicClosure H.F)
      (algebraMap H.F (AlgebraicClosure H.F) (H.i x)) ≤ 1
    rw [spectralNorm_extends]
    exact norm_iff a H x

#print axioms modelOfRestriction
#print axioms norm_iff
#print axioms spectral_embedding
end GlobalProof.FF.LocalClosure
end
