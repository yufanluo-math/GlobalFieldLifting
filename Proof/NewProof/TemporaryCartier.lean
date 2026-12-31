module

public import NewProof.TemporaryDualH1
public import NewProof.TemporaryDescent
public import NewProof.SelmerCohomology

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The dual action and descent of its one-cocycles

The twist on Hom(M,ℤ/m) is given by cyclotomic multiplication after
precomposition with the inverse action on M.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia
variable {G P B Γ Q M : Type} [Group G] [TopologicalSpace G] [Group Γ]
    [Group Q] [TopologicalSpace Q] {X : Sites G P B} {S : Finset P} {π : G →* Q}
    {m : ℕ} [AddCommGroup M] [Module (ZMod m) M]
    {σ : Q →* Γ} {χ : Γ →* (ZMod m)ˣ} {ρ : Γ →* (M ≃ₗ[ZMod m] M)}
local notation "A" => ZMod m
local notation "Vd" => (M →ₗ[A] A)

def transform (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ) (x : Γ) (f : Vd) : Vd :=
  (χ x).val • f.comp (ρ x⁻¹).toLinearMap

theorem transform_one (f : Vd) : transform ρ χ 1 f = f := by
  ext v
  simp [transform]

theorem transform_mul (x y : Γ) (f : Vd) :
    transform ρ χ (x*y) f = transform ρ χ x (transform ρ χ y f) := by
  ext v
  simp [transform,mul_inv_rev,mul_assoc]

def twist (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ) : Γ →* (Vd ≃ₗ[A] Vd) where
  toFun x := {
    toFun := transform ρ χ x
    invFun := transform ρ χ x⁻¹
    left_inv := fun f => by rw [← transform_mul,inv_mul_cancel,transform_one]
    right_inv := fun f => by rw [← transform_mul,mul_inv_cancel,transform_one]
    map_add' := by intro f g; ext v; simp [transform,mul_add]
    map_smul' := by intro a f; ext v; simp [transform,mul_left_comm] }
  map_one' := LinearEquiv.ext transform_one
  map_mul' := fun x y => LinearEquiv.ext (transform_mul x y)

abbrev cartier (σ : Q →* Γ) (ρ : Γ →* (M ≃ₗ[A] M)) (χ : Γ →* Aˣ)
    (lc : IsLocallyConstant σ) : Selmer.Action A Q where
  M := ModuleCat.of A Vd
  act := (twist ρ χ).comp σ
  lc f := lc.comp (fun x => twist ρ χ x f)

namespace ByInertia
variable (H : ByInertia X S π) (lc : IsLocallyConstant σ)
local notation "D" => cartier σ ρ χ lc
local notation "Y" => tests X (σ.comp π) ρ χ S

def inflate : Selmer.Action.cycles D →ₗ[A] Y where
  toFun η := by
    refine ⟨η.val ∘ π,η.property.1.comp_continuous H.quotient.continuous,?_,?_⟩
    · intro x y v
      rw [Function.comp_apply,map_mul,η.property.2]
      change η.val (π x) v + (χ (σ (π x))).val * η.val (π y) (ρ ((σ (π x))⁻¹) v) = _
      rfl
    · intro r hr g hg
      rw [Function.comp_apply,H.inertia r hr g hg]
      have e := η.property.2 1 1
      rw [one_mul,map_one] at e
      exact add_left_cancel (e.symm.trans (add_zero (η.val 1)).symm)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem inflate_surjective :
    Function.Surjective (H.inflate (ρ := ρ) (χ := χ) lc) := by
  intro η
  have un : Supported₁ X S η.val := by
    intro r hr g hg x
    ext v
    rw [η.property.2.1,η.property.2.2 r hr g hg,LinearMap.zero_apply,mul_zero,add_zero]
  obtain ⟨f,hf,h⟩ := H.supported₁.mp ⟨η.property.1,un⟩
  refine ⟨⟨f,hf,?_⟩,Subtype.ext (funext fun x => (h x).symm)⟩
  intro a b
  obtain ⟨x,rfl⟩ := H.quotient.surjective a
  obtain ⟨y,rfl⟩ := H.quotient.surjective b
  change f (π x*π y) = f (π x) + transform ρ χ (σ (π x)) (f (π y))
  rw [← map_mul,← h,← h,← h]
  ext v
  change η.val (x*y) v = η.val x v + (χ (σ (π x))).val * η.val y (ρ ((σ (π x))⁻¹) v)
  rw [η.property.2.1]
  rfl

theorem inflate_boundary (η : Selmer.Action.cycles D) :
    H.inflate (ρ := ρ) (χ := χ) lc η ∈ dualBoundaries X (σ.comp π) ρ χ S ↔
      (D).cl η = 0 := by
  rw [Selmer.Action.zero_iff]
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e,?_⟩
    intro q
    obtain ⟨x,rfl⟩ := H.quotient.surjective q
    apply LinearMap.ext
    intro v
    change (χ (σ (π x))).val * e (ρ ((σ (π x))⁻¹) v) - e v = η.val (π x) v
    exact (he x v).symm
  · rintro ⟨e,he⟩
    refine ⟨e,fun x v => ?_⟩
    change η.val (π x) v = _
    rw [← he]
    change (χ (σ (π x))).val * e (ρ ((σ (π x))⁻¹) v) - e v = _
    rfl

#print axioms inflate_surjective
#print axioms inflate_boundary
end ByInertia
end NewProof.Temporary.PT
end
