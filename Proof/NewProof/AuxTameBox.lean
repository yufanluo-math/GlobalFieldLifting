module

public import NewProof.AuxTameFrame

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A fixed neighbourhood of diagonal and root pairs
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix Local LiftingAudit IsDiscreteValuationRing

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    {i j : I} {π y : R} {q s w r d : ℕ} {h : i ≠ j} {x : I → Rˣ}
local notation "M" => Matrix I I R

structure Box (π : R) (d q : ℕ) (x : I → Rˣ) (h : i ≠ j) (y : R) where
  P : GL I R
  v : I → Rˣ
  b : R
  nearP : red π d P = 1
  nearX : red π d (X v) = red π d (X x)
  nearY : red π d (Y h b) = red π d (Y h y)
  det : ∏ k, v k = 1
  root : (v i : R) = (q:R) * (v j : R)

namespace Box

def center (π : R) (d : ℕ) (h : i ≠ j) (y : R) (hd : ∏ k, x k = 1)
    (hr : (x i : R) = (q:R) * (x j : R)) : Box π d q x h y :=
  ⟨1,x,y,map_one _,rfl,rfl,hd,hr⟩

variable (B : Box π d q x h y)

def F := B.P * X B.v * B.P⁻¹

def T := B.P * Y h B.b * B.P⁻¹

theorem detF : GeneralLinearGroup.det B.F = 1 := by
  rw [F,map_mul,map_mul,map_inv,X_det,B.det,mul_one,mul_inv_cancel]

theorem detT : GeneralLinearGroup.det B.T = 1 := by
  rw [T,map_mul,map_mul,map_inv,Y_det,mul_one,mul_inv_cancel]

theorem relation : B.F * B.T * B.F⁻¹ = B.T ^ q := by
  let f := MulAut.conj B.P
  change f (X B.v) * f (Y h B.b) * (f (X B.v))⁻¹ = (f (Y h B.b)) ^ q
  rw [← map_inv,← map_mul,← map_mul,← map_pow,tame h B.det B.root]

theorem nearF : red π d B.F = red π d (X x) := by
  rw [F,map_mul,map_mul,map_inv,B.nearP,B.nearX,one_mul,inv_one,mul_one]

theorem nearT : red π d B.T = red π d (Y h y) := by
  rw [T,map_mul,map_mul,map_inv,B.nearP,B.nearY,one_mul,inv_one,mul_one]

theorem nearV (k : I) : π^d ∣ (B.v k : R) - (x k : R) := by
  apply scalar_eq.mp
  have he := (GeneralLinearGroup.ext_iff _ _).mp B.nearX k k
  change principalAdicMk π d (diagonal (fun t => (B.v t : R)) k k) =
    principalAdicMk π d (diagonal (fun t => (x t : R)) k k) at he
  rwa [diagonal_apply_eq,diagonal_apply_eq] at he

theorem gap [IsDomain R] [IsDiscreteValuationRing R] (hπ : Irreducible π) (hs : s < d)
    (hx : ∀ a b, a ≠ b → addVal R ((x a : R) - (x b : R)) = s) :
    Gap (π^s) B.v := by
  apply gap_of_addVal hπ
  intro a b hab
  apply Graded.regular_same_gap hπ (hx a b hab)
  rw [sub_sub_sub_comm]
  exact (pow_dvd_pow π hs).trans (dvd_sub (B.nearV a) (B.nearV b))

def L (s : ℕ) := rotated B.P (π^s) B.v h B.b

theorem constant [IsDomain R] (hπ : π ≠ 0) (hr : s+r ≤ d) :
    modCochain π r '' (B.L s : Set (Bool → M)) =
      modCochain π r '' (tangent (π^s) x h y : Set (Bool → M)) := by
  rw [L,rotated_image (red_one_weaken (by omega : r ≤ d) B.nearP)]
  exact tangent_constant hπ (red_weaken hr B.nearX) (red_weaken hr B.nearY)

#print axioms gap
#print axioms constant
end Box
end NewProof.AuxTame
