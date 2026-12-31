module

public import NewProof.SelmerCharacters
public import Mathlib.Algebra.Module.ZMod

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Cancellation at arbitrary finite exponent

Over ℤ/m a vector-space argument is unavailable. Additive
characters of finite groups separate points, which is sufficient
to realize the adjustment of the unramified component.
-/
noncomputable section
namespace NewProof.Moving.Number
open Selmer
variable {m : ℕ} [NeZero m]

def embed (m : ℕ) [NeZero m] : ZMod m →+ RationalCircle :=
  ZMod.lift m ⟨zmultiplesHom RationalCircle ((1 / (m : ℚ) : ℚ) : RationalCircle),by
    change (m : ℤ) • ((1 / (m : ℚ) : ℚ) : RationalCircle) = 0
    rw [← AddCircle.coe_zsmul,AddCircle.coe_eq_zero_iff]
    refine ⟨1,?_⟩
    rw [one_smul,zsmul_eq_mul,Int.cast_natCast]
    rw [← mul_div_assoc,mul_one,div_self (show (m : ℚ) ≠ 0 by exact_mod_cast NeZero.ne m)]⟩

lemma embed_inj (m : ℕ) [NeZero m] : Function.Injective (embed m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  rw [embed,ZMod.lift_coe] at hx
  change a • ((1 / (m : ℚ) : ℚ) : RationalCircle) = 0 at hx
  rw [← AddCircle.coe_zsmul,AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨n,hn⟩ := hx
  rw [zsmul_eq_mul,zsmul_eq_mul,mul_one,← mul_div_assoc,mul_one] at hn
  have e : n * (m : ℤ) = a := by
    exact_mod_cast (eq_div_iff (show (m : ℚ) ≠ 0 by exact_mod_cast NeZero.ne m)).mp hn
  rw [← e,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero]

lemma finite_bidual (Y : Type) [AddCommGroup Y] [Finite Y] :
    Function.Surjective (AddMonoidHom.eval : Y →+ (Y →+ RationalCircle) →+ RationalCircle) := by
  let E := (AddMonoidHom.eval : Y →+ (Y →+ RationalCircle) →+ RationalCircle)
  have inj : Function.Injective E := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    by_contra hn
    obtain ⟨f,hf⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hn
    exact hf (DFunLike.congr_fun hy f)
  obtain ⟨t⟩ := char_embedding Y
  have : Finite (Y →+ RationalCircle) := Finite.of_injective _ t.injective
  obtain ⟨s⟩ := char_embedding (Y →+ RationalCircle)
  have surj : Function.Surjective (t ∘ s ∘ E) :=
    Finite.surjective_of_injective (t.injective.comp (s.injective.comp inj))
  intro χ
  obtain ⟨y,h⟩ := surj (t (s χ))
  exact ⟨y,s.injective (t.injective h)⟩

variable {V Y : Type} [AddCommGroup V] [Module (ZMod m) V]
  [AddCommGroup Y] [Module (ZMod m) Y] [Finite Y]

theorem cancel (d : Y →ₗ[ZMod m] (V →ₗ[ZMod m] ZMod m)) (e : Y →ₗ[ZMod m] ZMod m)
    (h : ∀ y, d y = 0 → e y = 0) :
    ∃ u : V, ∀ y, e y + d y u = 0 := by
  let H := Y →+ RationalCircle
  let D : V →+ H := AddMonoidHom.mk'
    (fun v => (embed m).comp (d.flip v).toAddMonoidHom)
    (fun a b => AddMonoidHom.ext fun y =>
      show embed m (d y (a+b)) = embed m (d y a) + embed m (d y b) by rw [map_add,map_add])
  let a := (embed m).comp e.toAddMonoidHom
  have mem : -a ∈ D.toIntLinearMap.range := by
    refine range_of_annihilator D.toIntLinearMap (AddMonoidHom.id H)
      (finite_bidual Y) (-a) ?_
    intro y hy
    have z : d y = 0 := by
      apply LinearMap.ext
      intro v
      apply embed_inj m
      rw [LinearMap.zero_apply,map_zero]
      exact hy v
    change -(embed m (e y)) = 0
    rw [h y z,map_zero,neg_zero]
  obtain ⟨u,hu⟩ := mem
  refine ⟨u,fun y => embed_inj m ?_⟩
  have eq : embed m (d y u) = -(embed m (e y)) := DFunLike.congr_fun hu y
  rw [map_add,eq,map_zero,add_neg_cancel]

#print axioms cancel
end NewProof.Moving.Number
