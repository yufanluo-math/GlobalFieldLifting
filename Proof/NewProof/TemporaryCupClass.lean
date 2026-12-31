module

public import NewProof.TemporaryCupExact

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Descending the compact cup product to cohomology
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Moving
variable {G P B Γ L M : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m : ℕ} {χ : Γ →* (ZMod m)ˣ}
  [AddCommGroup M] [Module (ZMod m) M] {ρ : Γ →* (M ≃ₗ[ZMod m] M)}
  [Fintype L] [DecidableEq P] {t : L → B} [IsTopologicalGroup G]
  (lc : IsLocallyConstant σ) (hs : X.Supported (places X t) σ)
local notation "A" => ZMod m
local notation "Y" => tests X σ ρ χ (places X t)
local notation "Z" => cycles₂ X σ ρ t
local notation "U" => dualH1 X σ ρ χ (places X t)
local notation "W" => compactH3 X (χ.comp σ) t

def raw : Z →ₗ[A] Y →ₗ[A] cycles₃ X (χ.comp σ) t := by
  apply LinearMap.mk₂ _ (cupCycle lc hs)
  · intro u v η
    apply Subtype.ext
    apply Prod.ext
    · funext x y z
      change ev σ ρ χ (x*y) (η.val z) (u.val.1 x y + v.val.1 x y) =
        ev σ ρ χ (x*y) (η.val z) (u.val.1 x y) + ev σ ρ χ (x*y) (η.val z) (v.val.1 x y)
      simp only [ev,map_add,mul_add]
    · funext i x y
      change ev σ ρ χ x (η.val y) (u.val.2 i x + v.val.2 i x) =
        ev σ ρ χ x (η.val y) (u.val.2 i x) + ev σ ρ χ x (η.val y) (v.val.2 i x)
      simp only [ev,map_add,mul_add]
  · intro a u η
    apply Subtype.ext
    apply Prod.ext
    · funext x y z
      change ev σ ρ χ (x*y) (η.val z) (a • u.val.1 x y) =
        a • ev σ ρ χ (x*y) (η.val z) (u.val.1 x y)
      simp only [ev,map_smul,smul_eq_mul,mul_left_comm]
    · funext i x y
      change ev σ ρ χ x (η.val y) (a • u.val.2 i x) = a • ev σ ρ χ x (η.val y) (u.val.2 i x)
      simp only [ev,map_smul,smul_eq_mul,mul_left_comm]
  · intro u η ξ
    apply Subtype.ext
    apply Prod.ext
    · funext x y z
      change ev σ ρ χ (x*y) (η.val z + ξ.val z) (u.val.1 x y) =
        ev σ ρ χ (x*y) (η.val z) (u.val.1 x y) + ev σ ρ χ (x*y) (ξ.val z) (u.val.1 x y)
      simp only [ev,LinearMap.add_apply,mul_add]
    · funext i x y
      change ev σ ρ χ x (η.val y + ξ.val y) (u.val.2 i x) =
        ev σ ρ χ x (η.val y) (u.val.2 i x) + ev σ ρ χ x (ξ.val y) (u.val.2 i x)
      simp only [ev,LinearMap.add_apply,mul_add]
  · intro a u η
    apply Subtype.ext
    apply Prod.ext
    · funext x y z
      change ev σ ρ χ (x*y) (a • η.val z) (u.val.1 x y) =
        a • ev σ ρ χ (x*y) (η.val z) (u.val.1 x y)
      simp only [ev,LinearMap.smul_apply,smul_eq_mul,mul_left_comm]
    · funext i x y
      change ev σ ρ χ x (a • η.val y) (u.val.2 i x) = a • ev σ ρ χ x (η.val y) (u.val.2 i x)
      simp only [ev,LinearMap.smul_apply,smul_eq_mul,mul_left_comm]

def cupRight (u : Z) : U →ₗ[A] W :=
  (dualBoundaries X σ ρ χ (places X t)).liftQ
    ((boundaries₃ X (χ.comp σ) t).mkQ.comp (raw (ρ := ρ) (χ := χ) lc hs u)) (by
      intro η hη
      exact (zero_iff₃ (cupCycle lc hs u η)).mpr (second_boundary lc hs u hη))

theorem cupRight_mk (u : Z) (η : Y) :
    cupRight (ρ := ρ) (χ := χ) lc hs u ((dualBoundaries X σ ρ χ (places X t)).mkQ η) =
      (boundaries₃ X (χ.comp σ) t).mkQ (raw (ρ := ρ) (χ := χ) lc hs u η) := rfl

def cupRightLinear : Z →ₗ[A] U →ₗ[A] W where
  toFun := cupRight (ρ := ρ) (χ := χ) lc hs
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro x
    obtain ⟨η,rfl⟩ := (dualBoundaries X σ ρ χ (places X t)).mkQ_surjective x
    rw [LinearMap.add_apply,cupRight_mk,cupRight_mk,cupRight_mk,
      map_add,LinearMap.add_apply,map_add]
  map_smul' := by
    intro a u
    apply LinearMap.ext
    intro x
    obtain ⟨η,rfl⟩ := (dualBoundaries X σ ρ χ (places X t)).mkQ_surjective x
    rw [LinearMap.smul_apply,cupRight_mk,cupRight_mk,map_smul,LinearMap.smul_apply,map_smul]
    rfl

def compactCup : compactH2 X σ ρ t →ₗ[A] U →ₗ[A] W :=
  (boundaries₂ X σ ρ t).liftQ (cupRightLinear (ρ := ρ) (χ := χ) lc hs) (by
    intro z hz
    apply LinearMap.ext
    intro x
    obtain ⟨η,rfl⟩ := (dualBoundaries X σ ρ χ (places X t)).mkQ_surjective x
    exact (zero_iff₃ (cupCycle lc hs z η)).mpr (first_boundary lc hs hz η))

theorem compactCup_mk (z : Z) (η : Y) :
    compactCup (ρ := ρ) (χ := χ) lc hs ((boundaries₂ X σ ρ t).mkQ z)
      ((dualBoundaries X σ ρ χ (places X t)).mkQ η) =
      (boundaries₃ X (χ.comp σ) t).mkQ (cupCycle lc hs z η) := rfl

#print axioms compactCup
#print axioms compactCup_mk
end NewProof.Temporary.PT
end
