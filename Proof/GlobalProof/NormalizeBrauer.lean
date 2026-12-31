module

public import GlobalProof.NormalizeExact

@[expose] public section


/-!
# The local Brauer group with separable coefficients

Adapted from SelmerBrauer and SelmerUnifiedLocalCharacter. A local
comparison is specified by a continuous group isomorphism. This permits
the completion to have positive characteristic.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Moving.Number NewProof.Temporary.PT NewProof.Selmer
open NewProof.Selmer.Unified NewProof.Selmer.Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000
variable (F E : Type) [Field F] [Field E] [Algebra F E]

def action (g : Gal(E/F)) : MulAut Eˣ := Units.mapEquiv g.toRingEquiv.toMulEquiv

abbrev TwoUnits := Gal(E/F) → Gal(E/F) → Eˣ

def brauerCycles : Subgroup (TwoUnits F E) where
  carrier := {z | IsLocallyConstant (Function.uncurry z) ∧
    ∀ g h k, z g h * z (g*h) k = action F E g (z h k) * z g (h*k)}
  one_mem' := ⟨IsLocallyConstant.const 1, fun _ _ _ => by simp⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨hx.1.mul hy.1,?_⟩
    intro g h k
    simp only [Pi.mul_apply,map_mul]
    rw [mul_mul_mul_comm,hx.2,hy.2,mul_mul_mul_comm]
  inv_mem' := by
    intro x hx
    refine ⟨hx.1.inv,?_⟩
    intro g h k
    simp only [Pi.inv_apply,map_inv,← mul_inv,hx.2]

def brauerBoundaries : Subgroup (brauerCycles F E) where
  carrier := {z | ∃ f : Gal(E/F) → Eˣ, IsLocallyConstant f ∧
    ∀ g h, z.val g h = action F E g (f h) / f (g*h) * f g}
  one_mem' := ⟨1,IsLocallyConstant.const 1,fun _ _ => by simp⟩
  mul_mem' := by
    rintro x y ⟨f,hf,hx⟩ ⟨b,hb,hy⟩
    refine ⟨f*b,hf.mul hb,fun g h => ?_⟩
    simp only [Subgroup.coe_mul,Pi.mul_apply,hx,hy,map_mul]
    simp only [div_eq_mul_inv,mul_inv]
    ac_rfl
  inv_mem' := by
    rintro x ⟨f,hf,hx⟩
    refine ⟨f⁻¹,hf.inv,fun g h => ?_⟩
    simp only [Subgroup.coe_inv,Pi.inv_apply,hx,map_inv]
    simp only [div_eq_mul_inv,mul_inv]

abbrev BrauerAt := Additive (brauerCycles F E ⧸ brauerBoundaries F E)

def brauerRead (z : TwoUnits F E) : BrauerAt F E := by
  classical
  exact if h : z ∈ brauerCycles F E then
    Additive.ofMul (QuotientGroup.mk' (brauerBoundaries F E) ⟨z,h⟩) else 0

lemma brauerRead_cycle (z : TwoUnits F E) (h : z ∈ brauerCycles F E) :
    brauerRead F E z = Additive.ofMul (QuotientGroup.mk' (brauerBoundaries F E) ⟨z,h⟩) := by
  rw [brauerRead,dif_pos h]

lemma brauerRead_change (c d : TwoUnits F E)
    (hc : c ∈ brauerCycles F E) (hd : d ∈ brauerCycles F E)
    (f : Gal(E/F) → Eˣ) (hf : IsLocallyConstant f)
    (eq : ∀ g h, c g h * (action F E g (f h) / f (g*h) * f g) = d g h) :
    brauerRead F E c = brauerRead F E d := by
  rw [brauerRead_cycle _ _ _ hc,brauerRead_cycle _ _ _ hd]
  apply congrArg Additive.ofMul
  refine QuotientGroup.eq.mpr ⟨f,hf,?_⟩
  intro g h
  change (c g h)⁻¹ * d g h = _
  rw [← eq,inv_mul_cancel_left]

variable {F E}
variable {H : Type} [Group H] [TopologicalSpace H]
  {m : ℕ} [NeZero m] {ω : H →* (ZMod m)ˣ}

structure LocalRoot (F E : Type) [Field F] [Field E] [Algebra F E] (ω : H →* (ZMod m)ˣ) where
  equiv : Gal(E/F) ≃* H
  continuous : Continuous equiv
  inverse : Continuous equiv.symm
  ξ : E
  primitive : IsPrimitiveRoot ξ m
  action : ∀ g, g ξ = ξ ^ (ω (equiv g)).val.val

namespace LocalRoot
variable (a : LocalRoot F E ω)

def toUnits (c : scalarCycles ω) : TwoUnits F E :=
  fun g h => (roots a.primitive (c.val (a.equiv g) (a.equiv h))).toMul

lemma closed (c : scalarCycles ω) : a.toUnits c ∈ brauerCycles F E := by
  refine ⟨(c.property.1.comp_continuous (a.continuous.prodMap a.continuous)).comp
    (fun x => (roots a.primitive x).toMul),?_⟩
  intro g h k
  unfold toUnits
  change _ = (g • (roots a.primitive (c.val (a.equiv h) (a.equiv k))).toMul) * _
  rw [act_roots a.primitive g _ (a.action g)]
  simp only [map_mul]
  have e := congrArg (roots a.primitive)
    (assoc_of_closed c.property.2 (a.equiv g) (a.equiv h) (a.equiv k))
  rw [map_add,map_add] at e
  exact congrArg Additive.toMul e

variable [IsSepClosure F E] [NeZero (m : E)]

theorem zero_iff (c : scalarCycles ω) :
    brauerRead F E (a.toUnits c) = 0 ↔ c ∈ scalarBoundaries ω := by
  rw [brauerRead_cycle F E _ (a.closed c)]
  change QuotientGroup.mk' (brauerBoundaries F E) ⟨a.toUnits c,a.closed c⟩ = 1 ↔ _
  refine (QuotientGroup.eq_one_iff _).trans ?_
  constructor
  · rintro ⟨f,hf,ef⟩
    let : IsSepClosed E := IsSepClosure.sep_closed F
    obtain ⟨d,hd,ed⟩ := exactness a.primitive (fun g => ω (a.equiv g)) a.action
      (fun g h => c.val (a.equiv g) (a.equiv h)) f hf ef
    refine ⟨d ∘ a.equiv.symm,hd.comp_continuous a.inverse,?_⟩
    intro x y
    obtain ⟨g,rfl⟩ := a.equiv.surjective x
    obtain ⟨h,rfl⟩ := a.equiv.surjective y
    simp only [Function.comp_apply,← map_mul,a.equiv.symm_apply_apply]
    exact (ed g h).symm
  · rintro ⟨d,hd,ed⟩
    refine ⟨fun g => (roots a.primitive (d (a.equiv g))).toMul,
      (hd.comp_continuous a.continuous).comp (fun x => (roots a.primitive x).toMul),?_⟩
    intro g h
    change (roots a.primitive (c.val (a.equiv g) (a.equiv h))).toMul = _
    change _ = (g • (roots a.primitive (d (a.equiv h))).toMul) / _ * _
    rw [ed,map_add,map_sub,act_roots a.primitive g _ (a.action g),← map_mul a.equiv]
    rfl

def cochainClass : scalarCycles ω →+ BrauerAt F E := AddMonoidHom.mk'
    (fun c => brauerRead F E (a.toUnits c)) (by
  intro x y
  rw [brauerRead_cycle F E _ (a.closed _),brauerRead_cycle F E _ (a.closed x),
    brauerRead_cycle F E _ (a.closed y)]
  have e : (⟨a.toUnits (x+y),a.closed _⟩ : brauerCycles F E) =
      ⟨a.toUnits x,a.closed x⟩ * ⟨a.toUnits y,a.closed y⟩ := by
    apply Subtype.ext
    funext g h
    change (roots a.primitive (x.val _ _ + y.val _ _)).toMul = _
    rw [map_add]
    rfl
  rw [e,map_mul]
  rfl)

lemma descends : ∃ f : scalarH2 ω →+ BrauerAt F E,
    ∀ c, f ((scalarBoundaries ω).mkQ c) = brauerRead F E (a.toUnits c) := by
  obtain ⟨f,hf⟩ := Compact.through_quotient (A := BrauerAt F E) (Y := scalarH2 ω) (scalarBoundaries ω).mkQ.toAddMonoidHom
    (Submodule.mkQ_surjective _) a.cochainClass
    (fun c h => (a.zero_iff c).mpr ((Submodule.Quotient.mk_eq_zero _).mp h))
  exact ⟨f,hf⟩

def classMap : scalarH2 ω →+ BrauerAt F E := a.descends.choose

lemma classMap_apply (c : scalarCycles ω) :
    a.classMap ((scalarBoundaries ω).mkQ c) = brauerRead F E (a.toUnits c) :=
  a.descends.choose_spec c

theorem classMap_injective : Function.Injective a.classMap := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  obtain ⟨c,rfl⟩ := Submodule.mkQ_surjective (scalarBoundaries ω) x
  rw [classMap_apply]
  intro hc
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((a.zero_iff c).mp hc)

def invariant (ν : BrauerAt F E →+ RationalCircle) : scalarH2 ω →ₗ[ZMod m] ZMod m :=
  readCharacter m ((ν).comp a.classMap)

lemma invariant_apply (ν : BrauerAt F E →+ RationalCircle) (c : scalarCycles ω) :
    embed m (a.invariant ν ((scalarBoundaries ω).mkQ c)) =
      ν (brauerRead F E (a.toUnits c)) := by
  rw [← classMap_apply]
  exact readCharacter_apply ((ν).comp a.classMap) _

theorem invariant_injective {ν : BrauerAt F E →+ RationalCircle} (h : Function.Injective (ν)) :
    Function.Injective (a.invariant ν) := by
  intro x y e
  apply a.classMap_injective
  apply h
  exact (readCharacter_apply ((ν).comp a.classMap) x).symm.trans
    ((congrArg (embed m) e).trans (readCharacter_apply ((ν).comp a.classMap) y))

#print axioms invariant_injective
end LocalRoot
end GlobalProof.FF.Normalize
end
