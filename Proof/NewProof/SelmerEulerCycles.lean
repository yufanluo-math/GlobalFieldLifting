module

public import NewProof.SelmerEulerTwo
public import FiniteSelmerExactCount

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The first two cohomology orders in terms of continuous cycles. -/
noncomputable section
namespace NewProof.Selmer.Action
set_option maxRecDepth 7000
set_option maxHeartbeats 260000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] (T : Action R G)

open LiftingAudit.FiniteSelmerExactCount

theorem card_H1 : Nat.card T.H1 * Nat.card T.M = Nat.card T.cycles * Nat.card T.H0 := by
  have h : Nat.card T.M = Nat.card T.d.ker * Nat.card T.d.range := card_map T.d.toAddMonoidHom
  have f : Nat.card T.cycles = Nat.card T.H1 * Nat.card T.d.range :=
    T.d.range.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
  rw [h,f]
  change _ = _ * Nat.card T.d.ker
  ring

variable [IsTopologicalGroup G]

def ker_d1 : T.d1.ker ≃ T.cycles where
  toFun x := ⟨x.val.val,x.val.property,by
    intro g h
    have h' : T.act g (x.val.val h) - x.val.val (g*h) + x.val.val g = 0 :=
      congrFun (congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp x.property)) g) h
    rw [add_comm,← add_sub_assoc,sub_eq_zero] at h'
    exact h'.symm⟩
  invFun x := ⟨⟨x.val,x.property.1⟩,by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    funext g h
    change T.act g (x.val h) - x.val (g*h) + x.val g = 0
    rw [x.property.2]
    abel⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_H2 : Nat.card T.H2 * Nat.card T.C1 = Nat.card T.Z2 * Nat.card T.cycles := by
  have h : Nat.card T.C1 = Nat.card T.d1.ker * Nat.card T.d1.range := card_map T.d1.toAddMonoidHom
  have f : Nat.card T.Z2 = Nat.card T.H2 * Nat.card T.d1.range :=
    T.d1.range.toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
  rw [h,f,Nat.card_congr T.ker_d1]
  ring

variable [DiscreteTopology G]

omit [IsTopologicalGroup G] in
def allCochains : T.C1 ≃ (G → T.M) where
  toFun := Subtype.val
  invFun x := ⟨x,IsLocallyConstant.of_discrete x⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [IsTopologicalGroup G] in
theorem card_C1 [Finite G] [Finite T.M] :
    Nat.card T.C1 = (Nat.card T.M)^(Nat.card G) := by
  rw [Nat.card_congr T.allCochains,Nat.card_fun]

#print axioms card_H2
end NewProof.Selmer.Action
