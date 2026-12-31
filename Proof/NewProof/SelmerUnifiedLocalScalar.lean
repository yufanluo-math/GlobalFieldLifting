module

public import NewProof.SelmerUnifiedLocalKummer
public import NewProof.TemporaryScalarH2

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The map from a local scalar class to its actual Brauer class

Any isomorphic presentation of a local absolute group may be used.
The kernel is calculated on cochains by Kummer exactness.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NumberField NewProof.Local NewProof.Selmer.Number Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S : Finset (Place K)}

open NewProof.Moving.Number NewProof.Temporary.PT
variable {H : Type} [Group H] [TopologicalSpace H] {v : Place K}
  {m : ℕ} [NeZero m] {ω : H →* (ZMod m)ˣ}

structure LocalRoot (v : Place K) (ω : H →* (ZMod m)ˣ) where
  equiv : GroupAt v ≃* H
  continuous : Continuous equiv
  inverse : Continuous equiv.symm
  ξ : ClosureAt v
  primitive : IsPrimitiveRoot ξ m
  action : ∀ g, autAt v g ξ = ξ ^ (ω (equiv g)).val.val

namespace LocalRoot
variable (a : LocalRoot v ω)

def toUnits (c : scalarCycles ω) : TwoUnits v :=
  fun g h => (roots a.primitive (c.val (a.equiv g) (a.equiv h))).toMul

lemma closed (c : scalarCycles ω) : a.toUnits c ∈ brauerCycles v := by
  refine ⟨(c.property.1.comp_continuous (a.continuous.prodMap a.continuous)).comp
    (fun x => (roots a.primitive x).toMul),?_⟩
  intro g h k
  unfold toUnits
  rw [act_at v a.primitive g _ (a.action g)]
  simp only [map_mul]
  have e := congrArg (roots a.primitive)
    (assoc_of_closed c.property.2 (a.equiv g) (a.equiv h) (a.equiv k))
  rw [map_add,map_add] at e
  exact congrArg Additive.toMul e

theorem zero_iff (c : scalarCycles ω) :
    brauerRead v (a.toUnits c) = 0 ↔ c ∈ scalarBoundaries ω := by
  rw [brauerRead_cycle v _ (a.closed c)]
  change QuotientGroup.mk' (brauerBoundaries v) ⟨a.toUnits c,a.closed c⟩ = 1 ↔ _
  refine (QuotientGroup.eq_one_iff _).trans ?_
  constructor
  · rintro ⟨f,hf,ef⟩
    obtain ⟨d,hd,ed⟩ := local_kummer v a.primitive (fun g => ω (a.equiv g)) a.action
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
    rw [ed,map_add,map_sub,act_at v a.primitive g _ (a.action g),← map_mul a.equiv]
    rfl

#print axioms zero_iff
end LocalRoot
end NewProof.Selmer.Unified
