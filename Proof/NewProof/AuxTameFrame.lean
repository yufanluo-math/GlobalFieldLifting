module

public import NewProof.AuxTameConstant
public import NewProof.AuxTameRank

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A change of frame close to the identity
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix Local LiftingAudit

variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R]
    {π D y : R} {r : ℕ} {i j : I} {h : i ≠ j} {x : I → Rˣ}
local notation "M" => Matrix I I R

def frame (P : GL I R) : M ≃ₗ[R] M where
  toFun A := P.val * A * P⁻¹.val
  invFun A := P⁻¹.val * A * P.val
  left_inv A := by
    dsimp only
    rw [← mul_assoc,← mul_assoc,Units.inv_mul,one_mul,mul_assoc,Units.inv_mul,mul_one]
  right_inv A := by
    dsimp only
    rw [← mul_assoc,← mul_assoc,Units.mul_inv,one_mul,mul_assoc,Units.mul_inv,mul_one]
  map_add' A B := by rw [mul_add,add_mul]
  map_smul' a A := by rw [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul]

theorem frame_mul (P : GL I R) (A B : M) :
    frame P (A*B) = frame P A * frame P B := by
  change P.val * (A*B) * P⁻¹.val = P.val * A * P⁻¹.val * (P.val * B * P⁻¹.val)
  rw [← mul_assoc _ _ P⁻¹.val,← mul_assoc _ P.val, mul_assoc _ P⁻¹.val,Units.inv_mul,
    mul_one,← mul_assoc P.val A B]

theorem frame_cob (P V : GL I R) (U : M) :
    frame P (cob V U) = cob (P * V * P⁻¹) (frame P U) := by
  change frame P (U - V.val * U * V⁻¹.val) = frame P U -
    (P * V * P⁻¹).val * frame P U * (P * V * P⁻¹)⁻¹.val
  rw [map_sub,frame_mul,frame_mul,show (P * V * P⁻¹)⁻¹ = P * V⁻¹ * P⁻¹ by group]
  rfl

def act (P : GL I R) : (Bool → M) ≃ₗ[R] (Bool → M) :=
  LinearEquiv.piCongrRight (fun _ => frame P)

def rotated (P : GL I R) (D : R) (x : I → Rˣ) (h : i ≠ j) (y : R) :=
  (tangent D x h y).map (act P).toLinearMap

theorem rotated_saturated [IsDomain R] (P : GL I R)
    (gap : Gap D x) (hD : D ≠ 0) (hπ : π ≠ 0)
    (z : Bool → M) (hz : π • z ∈ rotated P D x h y) :
    z ∈ rotated P D x h y := by
  obtain ⟨w,hw,he⟩ := hz
  have he' : π • (act P).symm z = w := by
    apply (act P).injective
    rw [map_smul,LinearEquiv.apply_symm_apply]
    exact he.symm
  exact ⟨_,tangent_saturated gap hD hπ _ (he'.symm ▸ hw),
    (act P).apply_symm_apply z⟩

theorem rotated_rank [IsDomain R] [IsPrincipalIdealRing R] (P : GL I R)
    (gap : Gap D x) (hD : D ≠ 0) (h : i ≠ j) (y : R) :
    Module.finrank R (rotated P D x h y) = Fintype.card I ^ 2 - 1 :=
  ((act P).finrank_map_eq _).trans (tangent_rank gap hD h y)

theorem rotated_cob (P : GL I R) (D : R) (x : I → Rˣ) (h : i ≠ j) (y : R) (U : M) :
    pair (cob (P * X x * P⁻¹) U) (cob (P * Y h y * P⁻¹) U) ∈ rotated P D x h y := by
  refine ⟨_,tangent_cob D x h y ((frame P).symm U),?_⟩
  funext b
  cases b
  · exact (frame_cob P (X x) _).trans (congrArg (cob _) ((frame P).apply_symm_apply U))
  · exact (frame_cob P (Y h y) _).trans (congrArg (cob _) ((frame P).apply_symm_apply U))

theorem frame_near {P : GL I R} (hp : red π r P = 1) (A : M) :
    readM π r (frame P A) = readM π r A := by
  change readM π r (P.val * A * P⁻¹.val) = _
  rw [map_mul,map_mul,show readM π r P.val = 1 from congrArg Units.val hp,
    show readM π r P⁻¹.val = 1 from congrArg Units.val
      (show red π r P⁻¹ = 1 by rw [map_inv,hp,inv_one]),one_mul,mul_one]

theorem rotated_image {P : GL I R} (hp : red π r P = 1) :
    modCochain π r '' (rotated P D x h y : Set (Bool → M)) =
      modCochain π r '' (tangent D x h y : Set (Bool → M)) := by
  have same (z : Bool → M) : modCochain π r (act P z) = modCochain π r z :=
    funext fun k => frame_near hp (z k)
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,(same z).symm⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,same z⟩

theorem frame_step (P : GL I R) {a : ℕ} {V W : GL I R} {A : M}
    (he : readM π (a+r) (W.val * V⁻¹.val) = readM π (a+r) (1 + π^a • A)) :
    readM π (a+r) ((P * W * P⁻¹).val * (P * V * P⁻¹)⁻¹.val) =
      readM π (a+r) (1 + π^a • frame P A) := by
  have eq : frame P 1 = 1 := by
    change P.val * 1 * P⁻¹.val = _
    rw [mul_one,Units.mul_inv]
  have hh := congrArg (fun A => readM π (a+r) P.val * A * readM π (a+r) P⁻¹.val) he
  have hh' : readM π (a+r) (frame P (W.val * V⁻¹.val)) =
      readM π (a+r) (frame P (1 + π^a • A)) := by
    change readM π (a+r) (P.val * _ * P⁻¹.val) = readM π (a+r) (P.val * _ * P⁻¹.val)
    rw [map_mul,map_mul _ P.val,map_mul _ (P.val * _),map_mul _ P.val]
    exact hh
  rw [frame_mul,map_add (frame P),map_smul,eq] at hh'
  rw [show (P * V * P⁻¹)⁻¹ = P * V⁻¹ * P⁻¹ by group]
  exact hh'

#print axioms rotated_image
#print axioms frame_step
end NewProof.AuxTame
