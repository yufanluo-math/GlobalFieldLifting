module

public import Unconditional.TsenSplit
public import GroundTheory.ProfiniteCohomology.Factor
public import GlobalProof.CheboQuotient

@[expose] public section


/-! Factor a locally constant pair function after passage to the geometric
group. The finite field used here must be separable over the new base. -/
noncomputable section
namespace GlobalProof.FF.Tsen
open GroundTheory.ProfCoh IntermediateField
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 920000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

theorem cut_open (B : IntermediateField K Ω) (U : OpenNormalSubgroup Γ) :
    ∃ (E : IntermediateField B Ω) (_ : FiniteDimensional B E) (_ : IsGalois B E),
      ∀ g h : Gal(Ω/B), g.restrictNormal E = h.restrictNormal E →
        AlgEquiv.restrictScalarsHom K (h⁻¹*g) ∈ U := by
  have hu : {x : Gal(Ω/B) | AlgEquiv.restrictScalarsHom K x ∈ U} ∈ nhds (1 : Gal(Ω/B)) :=
    (U.toOpenSubgroup.isOpen.preimage (GroundTheory.Brauer.continuous_restrictScalarsHom B)).mem_nhds
      (show AlgEquiv.restrictScalarsHom K (1 : Gal(Ω/B)) ∈ U from by rw [map_one]; exact U.toSubgroup.one_mem)
  rw [krullTopology_mem_nhds_one_iff] at hu
  obtain ⟨D,fd,hD⟩ := hu
  let N := IntermediateField.normalClosure B D Ω
  let T := separableClosure B Ω
  let E := N ⊓ T
  let : IsGalois B E := IsGalois.mk
  refine ⟨E,inferInstance,inferInstance,fun g h he => ?_⟩
  apply hD
  rw [SetLike.mem_coe,IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let q := ringExpChar T
  let : ExpChar Ω q := expChar_of_injective_ringHom (algebraMap T Ω).injective q
  obtain ⟨m,z,hz⟩ := IsPurelyInseparable.pow_mem T q x
  have hs : x ^ q ^ m ∈ T := by rw [← hz]; exact z.property
  let y : E := ⟨x ^ q ^ m, pow_mem (show x ∈ N from IntermediateField.le_normalClosure D hx) _,hs⟩
  have hp : g (x ^ q ^ m) = h (x ^ q ^ m) := by
    change g (algebraMap E Ω y) = h (algebraMap E Ω y)
    rw [← AlgEquiv.restrictNormal_commutes g E,← AlgEquiv.restrictNormal_commutes h E,he]
  rw [map_pow,map_pow] at hp
  change h.symm (g x) = x
  exact h.symm_apply_eq.mpr ((iterateFrobenius Ω q m).injective hp)

theorem cut_pair (B : IntermediateField K Ω) {X : Type} (z : Γ → Γ → X)
    (hz : IsLocallyConstant (Function.uncurry z)) :
    ∃ (E : IntermediateField B Ω) (_ : FiniteDimensional B E) (_ : IsGalois B E),
      ∀ g g' h h' : Gal(Ω/B), g.restrictNormal E = g'.restrictNormal E →
        h.restrictNormal E = h'.restrictNormal E →
        z (g.restrictScalars K) (h.restrictScalars K) =
        z (g'.restrictScalars K) (h'.restrictScalars K) := by
  haveI : CompactSpace Γ := ag_compact K
  haveI : TotallyDisconnectedSpace Γ := ag_totallyDisconnected K
  let f (w : Fin 2 → Γ) := z (w 0) (w 1)
  have hf : IsLocallyConstant f :=
    hz.comp_continuous (f:=fun w : Fin 2 → Γ => (w 0,w 1))
      ((continuous_apply 0).prodMk (continuous_apply 1))
  obtain ⟨U,hU⟩ := exists_openNormalSubgroup_fin_of_isLocallyConstant hf
  obtain ⟨E,fd,gal,hE⟩ := cut_open B U
  refine ⟨E,fd,gal,fun g g' h h' eg eh => ?_⟩
  apply hU ![g.restrictScalars K,h.restrictScalars K] ![g'.restrictScalars K,h'.restrictScalars K]
  intro i
  fin_cases i
  · exact hE g' g eg.symm
  · exact hE h' h eh.symm

#print axioms cut_pair
end GlobalProof.FF.Tsen
end
