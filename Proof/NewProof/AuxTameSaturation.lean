module

public import NewProof.AuxTamePair

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Saturation at every inertia value and the unramified fibre
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R] {i j : I}
    {D y : R} {x : I → Rˣ} {h : i ≠ j}
local notation "M" => Matrix I I R

theorem inertia_for_any_solution (gap : Gap D x) (hD : D ≠ 0)
    {z : Bool → M} (hz : z ∈ tangent D x h y) {U : M}
    (hU : ∀ a b, a ≠ b → cob (X x) U a b = D * z false a b) :
    ∃ b : R, D • z true = cob (Y h y) U + b • N i j := by
  obtain ⟨_,_,V,c,hV,hc⟩ := hz
  obtain ⟨d,hd⟩ := gap.inertia_difference hD h y (U := V) (V := U)
    (fun a b hab => (hV a b hab).trans (hU a b hab).symm)
  exact ⟨d+c,by rw [hc,add_smul,← hd]; abel⟩

omit [Fintype I] in
theorem cancel_root (i j : I) (hD : D ≠ 0) (A : M)
    (ha : ∃ b : R, D • A = b • N i j) : ∃ b : R, A = b • N i j := by
  rw [root_iff] at ha ⊢
  intro a b hab
  exact (mul_eq_zero.mp (ha a b hab)).resolve_left hD

theorem tangent_saturated (gap : Gap D x) (hD : D ≠ 0) {r : R} (hr : r ≠ 0)
    (z : Bool → M) (hz : r • z ∈ tangent D x h y) : z ∈ tangent D x h y := by
  have ht := hz.1
  have ha := hz.2.1
  rw [Pi.smul_apply,trace_smul,smul_eq_mul] at ht
  rw [Pi.smul_apply,map_smul,smul_eq_mul] at ha
  obtain ⟨U,hU⟩ := gap.solve (z false)
  obtain ⟨b,hb⟩ := inertia_for_any_solution gap hD hz (U := r • U) (by
    intro a c hac
    rw [map_smul,Matrix.smul_apply,hU a c hac,Pi.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_left_comm])
  have eq : r • (D • z true - cob (Y h y) U) = b • N i j := by
    rw [smul_sub,smul_comm r D,← map_smul,sub_eq_iff_eq_add,add_comm]
    exact hb
  obtain ⟨c,hc⟩ := cancel_root i j hr _ ⟨b,eq⟩
  refine ⟨(mul_eq_zero.mp ht).resolve_left hr,(mul_eq_zero.mp ha).resolve_left hr,
    U,c,hU,?_⟩
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp hc

theorem vertical_root (gap : Gap D x) (hD : D ≠ 0)
    {z : Bool → M} (hz : z ∈ tangent D x h y) (h0 : z false = 0) :
    ∃ b : R, z true = b • N i j := by
  obtain ⟨b,hb⟩ := inertia_for_any_solution gap hD hz (U := 0)
    (by intro a c _; rw [h0,map_zero]; simp)
  rw [map_zero,zero_add] at hb
  exact cancel_root i j hD _ ⟨b,hb⟩

theorem unramified (gap : Gap D x) (hD : D ≠ 0) (z : Bool → M) (h : i ≠ j) :
    z ∈ tangent D x h 0 ↔ (z false).trace = 0 ∧ alpha i j (z false) = 0 ∧
      ∃ b : R, z true = b • N i j := by
  have hz (U : M) : cob (Y h (0:R)) U = 0 := by
    change U - (Y h (0:R)).val * U * (Y h (-(0:R))).val = 0
    rw [neg_zero,Y_val,zero_smul,add_zero,one_mul,mul_one,sub_self]
  constructor
  · rintro ⟨ht,ha,U,b,_,hb⟩
    rw [hz,zero_add] at hb
    exact ⟨ht,ha,cancel_root i j hD _ ⟨b,hb⟩⟩
  · rintro ⟨ht,ha,b,hb⟩
    obtain ⟨U,hU⟩ := gap.solve (z false)
    exact ⟨ht,ha,U,D*b,hU,by rw [hz,zero_add,hb,smul_smul]⟩

#print axioms tangent_saturated
#print axioms unramified
end NewProof.AuxTame
