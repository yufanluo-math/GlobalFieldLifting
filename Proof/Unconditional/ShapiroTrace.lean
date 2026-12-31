module

public import Unconditional.ShapiroSummand

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof.Selmer GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]


set_option backward.isDefEq.respectTransparency false

theorem inverse_multiple {M : Type} [AddCommGroup M] {d n : ℕ} [NeZero n]
    (h : d.Coprime n) (x : M) (kill : n • x = 0) :
    (d⁻¹ : ZMod n).val • (d • x) = x := by
  have val (i : ℕ) : cyclicMap x kill i = i • x := by
    rw [← Int.cast_natCast,cyclicMap,ZMod.lift_coe]
    exact natCast_zsmul x i
  rw [← mul_smul,← val,Nat.cast_mul,ZMod.val_inv_mul h,← Nat.cast_one (R:=ZMod n),val,one_smul]

namespace Cosets
variable (W : Cosets G H) [IsTopologicalGroup G] (T : Action ℤ G)
local notation "Y" => W.ind (T.restrict W.i W.ci)

def diagonal : T.Hom (Y) where
  map := asLinear (M:=T.M) (N:=(Y).M) (AddMonoidHom.mk'
    (fun a x => T.act (W.r x) a) (fun _ _ => funext fun x => map_add (T.act (W.r x)) _ _))
  equiv g t := by
    funext x
    change T.act (W.r x) (T.act g t) = T.act (W.i (W.u x g)) (T.act (W.r (W.shift g x)) t)
    have h := congrArg T.act (W.rule x g)
    rw [map_mul,map_mul] at h
    exact (congrArg (fun f : T.M ≃ₗ[ℤ] T.M => f t) h).symm

def shEquiv (g : G) : W.X ≃ W.X where
  toFun := W.shift g
  invFun := W.shift g⁻¹
  left_inv x := by rw [W.sh_mul,mul_inv_cancel,W.sh_one]
  right_inv x := by rw [W.sh_mul,inv_mul_cancel,W.sh_one]

section
variable [Fintype W.X]

def sumMap : (Y).Hom T where
  map := asLinear (M:=(Y).M) (N:=T.M) (AddMonoidHom.mk'
    (fun f => ∑ x, T.act (W.r x)⁻¹ (f x)) (by
      intro t u
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => map_add (T.act (W.r x)⁻¹) (t x) (u x))))
  equiv g t := by
    change (∑ x, T.act (W.r x)⁻¹ (T.act (W.i (W.u x g)) (t (W.shift g x)))) =
      T.act g (∑ x, T.act (W.r x)⁻¹ (t x))
    rw [map_sum]
    refine Fintype.sum_equiv (W.shEquiv g) _ _ (fun x => ?_)
    have he : (W.r x)⁻¹ * W.i (W.u x g) = g * (W.r (W.shift g x))⁻¹ := by
      apply mul_right_cancel (b:=W.r (W.shift g x))
      rw [mul_assoc,W.rule,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_one]
    have h := congrArg T.act he
    rw [map_mul,map_mul] at h
    exact congrArg (fun f : T.M ≃ₗ[ℤ] T.M => f (t (W.shift g x))) h

theorem total (t) : (W.sumMap T).map ((W.diagonal T).map t) = Nat.card W.X • t := by
  change (∑ x, T.act (W.r x)⁻¹ (T.act (W.r x) t)) = _
  have e (x) : T.act (W.r x)⁻¹ (T.act (W.r x) t) = t := by
    have h := map_mul T.act (W.r x)⁻¹ (W.r x)
    rw [inv_mul_cancel,map_one] at h
    exact (congrArg (fun f : T.M ≃ₗ[ℤ] T.M => f t) h).symm
  simp only [e,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card]

end

theorem retract {n : ℕ} [NeZero n] (h : (Nat.card W.X).Coprime n)
    (kill : ∀ x : T.M, n • x = 0) :
    ∃ r : (Y).Hom T, Function.LeftInverse r.map (W.diagonal T).map := by
  haveI := W.fin
  letI := Fintype.ofFinite W.X
  let k := ((Nat.card W.X)⁻¹ : ZMod n).val
  let r : (Y).Hom T := {
    map := k • (W.sumMap T).map
    equiv := fun g x => by rw [LinearMap.smul_apply,LinearMap.smul_apply,(W.sumMap T).equiv,map_nsmul] }
  refine ⟨r,fun t => ?_⟩
  change k • (W.sumMap T).map ((W.diagonal T).map t) = t
  rw [W.total]
  exact inverse_multiple h t (kill t)
end Cosets

#print axioms Cosets.retract
end GlobalProof.FF.Shapiro
end
