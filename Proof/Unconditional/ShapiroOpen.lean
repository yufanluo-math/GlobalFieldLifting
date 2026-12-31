module

public import Unconditional.ShapiroTrace
public import Mathlib.Topology.Algebra.OpenSubgroup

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

variable [IsTopologicalGroup G] [CompactSpace G] (J : Subgroup G) (op : IsOpen (J : Set G))
    (e : H ≃* J) (ce : Continuous e) (cs : Continuous e.symm)

omit [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace G] [TopologicalSpace H] in
theorem cosets_aux {a b : G} :
    (↑(a⁻¹) : G ⧸ J) = ↑(b⁻¹) ↔ ∃ h : H, (e h).val * b = a := by
  rw [QuotientGroup.eq,inv_inv]
  constructor
  · intro hab
    refine ⟨e.symm ⟨_,hab⟩,?_⟩
    rw [e.apply_symm_apply]
    exact inv_mul_cancel_right a b
  · rintro ⟨h,rfl⟩
    rw [mul_inv_cancel_right]
    exact (e h).property

include op ce cs in
theorem cosets :
    ∃ W : Cosets G H, (∀ h, W.i h = (e h).val) ∧ Nat.card W.X = J.index := by
  classical
  let X := G ⧸ J
  haveI : DiscreteTopology X := QuotientGroup.discreteTopology op
  let q (a : G) := (↑(a⁻¹) : G ⧸ J)
  have lq : IsLocallyConstant q := (IsLocallyConstant.iff_continuous _).mpr
    (QuotientGroup.continuous_mk.comp continuous_inv)
  let o := q 1
  let r (x : X) : G := if x = o then 1 else x.out⁻¹
  have ro : r o = 1 := if_pos rfl
  have qr (x : X) : q (r x) = x := by
    by_cases hx : x = o
    · rw [hx,ro]
    simp only [r,if_neg hx]
    unfold q
    rw [inv_inv]
    exact QuotientGroup.out_eq' _
  let i := J.subtype.comp e.toMonoidHom
  have fiber (a b : G) : q a = q b ↔ ∃ h, i h * b = a := cosets_aux J e
  let u (x : X) (g : G) := ((fiber (r x*g) (r (q (r x*g)))).mp (qr _).symm).choose
  have rule (x : X) (g : G) : i (u x g) * r (q (r x*g)) = r x*g :=
    ((fiber _ _).mp (qr _).symm).choose_spec
  have cu (x : X) : Continuous (u x) := by
    have hr := (lq.comp_continuous (f:=fun g => r x * g) (continuous_const.mul continuous_id)).comp r
    have hc : Continuous (fun g => (e (u x g)).val) := by
      have eq (g : G) : (e (u x g)).val = r x*g*(r (q (r x*g)))⁻¹ :=
        (eq_mul_inv_iff_mul_eq.mpr (rule x g))
      simp_rw [eq]
      exact (continuous_const.mul continuous_id).mul hr.continuous.inv
    have cc := cs.comp (show Continuous (fun g => e (u x g)) from
      continuous_induced_rng.mpr hc)
    simpa only [Function.comp_def,e.symm_apply_apply] using cc
  exact ⟨⟨X,J.quotient_finite_of_isOpen op,o,i,continuous_subtype_val.comp ce,
    Subtype.val_injective.comp e.injective,r,ro,q,qr,lq,fiber,u,cu,rule⟩,fun _ => rfl,rfl⟩

#print axioms cosets
end GlobalProof.FF.Shapiro
end
