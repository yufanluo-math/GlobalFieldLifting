module

public import NewProof.AuxTameBox
public import NewProof.AuxTameMotion

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The neighbourhood is stable under corrections from depth s + d

For a correction through precision r we require a ≥ 2s + r as well.
At d = s + w this follows from the first bound for every r ≤ w.
-/
noncomputable section
namespace NewProof.AuxTame.Box
open Matrix Local LiftingAudit IsLocalRing
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] [IsLocalRing R]
    {i j : I} {π y : R} {q s r d a : ℕ} {h : i ≠ j} {x : I → Rˣ}
    (B : Box π d q x h y)
local notation "M" => Matrix I I R

theorem move (hπ : π ∈ maximalIdeal R) (hd : 0 < d) (ha : s+d ≤ a) (hr : 2*s+r ≤ a)
    {z : Bool → M} (hz : z ∈ B.L s) :
    ∃ C : Box π d q x h y,
      readM π (a+r) (C.F.val * B.F⁻¹.val) = readM π (a+r) (1 + π^a • z false) ∧
      readM π (a+r) (C.T.val * B.T⁻¹.val) = readM π (a+r) (1 + π^a • z true) := by
  obtain ⟨w,hw,rfl⟩ := hz
  obtain ⟨P,u,b,hP,hu,hij,hx,hy,hF,hT⟩ := motion (l:=a-s) (a:=a) (r:=r)
    hπ (by omega) (by omega) (by omega) hw
  have hdep : d ≤ a-s := by omega
  let C : Box π d q x h y := {
    P := B.P * P
    v := u*B.v
    b := b
    nearP := by rw [map_mul,B.nearP,red_one_weaken hdep hP,one_mul]
    nearX := (red_weaken hdep hx).trans B.nearX
    nearY := (red_weaken hdep hy).trans B.nearY
    det := by simp only [Pi.mul_apply,Finset.prod_mul_distrib,hu,B.det,one_mul]
    root := by
      rw [Pi.mul_apply,Pi.mul_apply,Units.val_mul,Units.val_mul,hij,B.root,mul_left_comm] }
  have ef : C.F = B.P * (P * X (u*B.v) * P⁻¹) * B.P⁻¹ := by
    change B.P * P * X (u*B.v) * (B.P * P)⁻¹ = _
    group
  have et : C.T = B.P * (P * Y h b * P⁻¹) * B.P⁻¹ := by
    change B.P * P * Y h b * (B.P * P)⁻¹ = _
    group
  refine ⟨C,?_,?_⟩
  · rw [ef]
    exact frame_step B.P hF
  · rw [et]
    exact frame_step B.P hT

#print axioms move
end NewProof.AuxTame.Box
