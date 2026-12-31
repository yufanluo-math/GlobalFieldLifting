module

public import Unconditional.TsenGeometric
public import Unconditional.TsenDescent

@[expose] public section


/-! The geometric splitting needed for global reciprocity and the
local-global criterion, with no cohomological hypothesis. -/
noncomputable section
namespace GlobalProof.FF.Tsen
open GroundTheory.FunctionField IntermediateField GlobalProof.FF.Brauer Normalize NewProof.Temporary.PT
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 160000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

theorem split_restricted (B : IntermediateField K Ω) [Algebra.IsSeparable K B]
    (C : Type) [Field C] [IsAlgClosed C] [Algebra C B] [IsFunctionField C B]
    (z : brauerCycles K Ω) (hm : ∀ g h, (z.val g h).val ∈ B) :
    ∃ b : Gal(Ω/B) → Ωˣ, IsLocallyConstant b ∧
      (∀ g, IsSeparable K (b g).val) ∧ ∀ g h : Gal(Ω/B),
        z.val (g.restrictScalars K) (h.restrictScalars K) = factor b g h := by
  obtain ⟨E,fd,gal,he⟩ := cut_pair B z.val z.property.1
  let r : Gal(Ω/B) →* Γ := AlgEquiv.restrictScalarsHom K
  let w (g h : Gal(Ω/B)) := z.val (r g) (r h)
  have hw : Cocycle w := by
    intro g h t
    unfold w
    rw [map_mul,map_mul]
    exact z.property.2 _ _ _
  have m (g h) : (w g h).val ∈ E := E.algebraMap_mem (⟨_,hm (r g) (r h)⟩ : B)
  obtain ⟨b,lb,mb,hb⟩ := descend E w hw m he (split C B E)
  exact ⟨b,lb,fun g => sep_in_tower B E (mb g),hb⟩

theorem geoSplit (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] [IsFunctionField k K] :
    GeoSplit k K := by
  intro z hz
  let C := algebraicClosure k (AlgebraicClosure K)
  let B := IntermediateField.adjoin K (C : Set (AlgebraicClosure K))
  haveI : IsAlgClosed C := IsAlgClosure.isAlgClosed k
  letI : Algebra C B := (constants k K).toAlgebra
  haveI : IsFunctionField C B := base_field k K
  haveI : Algebra.IsSeparable K B := separable k K
  have hm (g h) : (z.val g h).val ∈ B := subset_adjoin K (C : Set (AlgebraicClosure K)) (mem_algebraicClosure_iff.mpr (hz g h))
  obtain ⟨b,hb,hs,he⟩ := split_restricted B C z hm
  obtain ⟨r,hr,er⟩ := to_geo k K
  have eq (g : geometric k K) : (r g).restrictScalars K = g.val := AlgEquiv.ext (er g)
  refine ⟨b ∘ r,hb.comp_continuous hr,fun g => hs (r g),?_⟩
  intro g h
  have e := he (r g) (r h)
  rw [eq,eq,factor,← map_mul r] at e
  have act (y) : r g • y = action K (AlgebraicClosure K) g.val y := Units.ext (er g _)
  rw [e,act, mul_div_assoc, mul_comm]
  rfl

#print axioms geoSplit
#check geoSplit
end GlobalProof.FF.Tsen
end
