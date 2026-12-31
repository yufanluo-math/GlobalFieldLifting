module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.Units

@[expose] public section


/-! Lift a prescribed generator across a finite cyclic quotient. The lift
remains a generator at the larger level and has exactly the selected value. -/
noncomputable section
namespace LiftingAudit.MarkedToralNativeInertia
set_option Elab.async false
set_option maxHeartbeats 800000

theorem lift_generator {C D : Type*} [Group C] [Finite C] [IsCyclic C] [Group D]
    (f : C →* D) (hf : Function.Surjective f) (z : D) (hz : ∀ y : D, ∃ a : ℕ, z^a=y) :
    ∃ g : C, f g=z ∧ ∀ x : C, ∃ n : ℕ, g^n=x := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_monoid_generator (α := C)
  obtain ⟨y,hy⟩ := hf z
  obtain ⟨a,ha⟩ := hx y
  obtain ⟨b,hb⟩ := hz (f x)
  have hfa : (f x)^a=z := (map_pow f x a).symm.trans ((congrArg f ha).trans hy)
  let n := orderOf (f x)
  let m := orderOf x
  have hm : NeZero m := ⟨(orderOf_pos x).ne'⟩
  have div : n∣m := orderOf_map_dvd f x
  have hpow : (f x)^(a*b)=(f x)^1 := by rw [pow_mul,hfa,hb,pow_one]
  have hab : (a : ZMod n)*(b : ZMod n)=1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one (R := ZMod n)]
    exact (ZMod.natCast_eq_natCast_iff ..).2 (pow_eq_pow_iff_modEq.mp hpow)
  have au : IsUnit (a : ZMod n) := IsUnit.of_mul_eq_one _ hab
  obtain ⟨V,hV⟩ := ZMod.unitsMap_surjective div au.unit
  let v := (V : ZMod m).val
  have hv : (v : ZMod n)=(a : ZMod n) := by
    calc
      _ = ZMod.cast (V : ZMod m) := by rw [← ZMod.cast_natCast div v, ZMod.natCast_zmod_val]
      _ = _ := (congrArg Units.val hV).trans au.unit_spec
  have hc : v.Coprime m := ZMod.val_coe_unit_coprime V
  obtain ⟨e,he⟩ := exists_pow_eq_self_of_coprime (x := x) hc
  refine ⟨x^v,?_,?_⟩
  · rw [map_pow,←hfa]
    exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).1 hv) (pow_orderOf_eq_one _)
  · intro y'
    obtain ⟨d,hd⟩ := hx y'
    exact ⟨e*d,by rw [pow_mul,he]; exact hd⟩

#print axioms lift_generator
end LiftingAudit.MarkedToralNativeInertia
