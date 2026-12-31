module

public import Unconditional.TsenFinite

@[expose] public section


/-! Descend the factor set to a finite Galois extension. After applying
Tsen, the splitting cochain takes values in that separable extension. -/
noncomputable section
namespace GlobalProof.FF.Tsen
open GroundTheory.FunctionField IntermediateField NewProof.Temporary.PT GlobalProof.FF.Brauer
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000

variable {F L : Type} [Field F] [Field L] [Algebra F L] [Normal F L]
local notation "G" => Gal(L/F)

theorem descend (E : IntermediateField F L) [FiniteDimensional F E] [IsGalois F E]
    (z : G → G → Lˣ) (hz : Cocycle z) (mem : ∀ g h, (z g h).val ∈ E)
    (he : ∀ g g' h h' : G, g.restrictNormal E = g'.restrictNormal E →
      h.restrictNormal E = h'.restrictNormal E → z g h = z g' h')
    (ts : AllSplit F E) :
    ∃ b : G → Lˣ, IsLocallyConstant b ∧ (∀ g, (b g).val ∈ E) ∧
      ∀ g h : G, z g h = factor b g h := by
  let r : G →* Gal(E/F) := AlgEquiv.restrictNormalHom E
  have onto : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective (F:=F) (K₁:=E) L
  let s (g : Gal(E/F)) := (onto g).choose
  have hs (g) : r (s g) = g := (onto g).choose_spec
  let j : Eˣ →* Lˣ := Units.map E.val
  have inj : Function.Injective j := fun _ _ h => Units.ext (E.val.injective (congrArg Units.val h))
  have act (g : G) (x : Eˣ) : j (r g • x) = g • (j x) :=
    Units.ext (AlgEquiv.restrictNormalHom_apply E g x.val)
  have pre (g h : G) : ∃ y : Eˣ, j y = z g h := by
    let a : E := ⟨_,mem g h⟩
    have na : a ≠ 0 := fun eq => (z g h).ne_zero (congrArg E.val eq)
    exact ⟨Units.mk0 a na,Units.ext rfl⟩
  let w (g h : Gal(E/F)) := (pre (s g) (s h)).choose
  have hw (g h : G) : j (w (r g) (r h)) = z g h :=
    (pre _ _).choose_spec.trans (he _ _ _ _ (hs (r g)) (hs (r h)))
  have hc : Cocycle w := by
    intro a b c
    obtain ⟨g,rfl⟩ := onto a
    obtain ⟨h,rfl⟩ := onto b
    obtain ⟨t,rfl⟩ := onto c
    apply inj
    rw [← map_mul r,← map_mul r,map_mul j,map_mul j,act,hw,hw,hw,hw]
    exact hz _ _ _
  obtain ⟨b,hb⟩ := ts w hc
  have hr : IsLocallyConstant r := (IsLocallyConstant.of_discrete (id : Gal(E/F) → Gal(E/F))).comp_continuous
    (InfiniteGalois.restrictNormalHom_continuous E)
  refine ⟨fun g => j (b (r g)),hr.comp (j ∘ b),fun g => (b (r g)).val.property,?_⟩
  intro g h
  rw [← hw g h,hb,factor,map_div,map_mul,act,factor,map_mul r]

#print axioms descend
end GlobalProof.FF.Tsen
end
