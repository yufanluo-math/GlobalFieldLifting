module

public import NewProof.TemporaryCochains

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Finiteness of dual test cocycles

For finite coefficients the coboundaries are finite already. Thus
finiteness of the usual global H¹ suffices for all the Chebotarev
applications in §5.1, including nonsplit coefficient actions.
-/
noncomputable section
attribute [local instance 2000] Submodule.module
namespace NewProof.Temporary.PT
open Inertia Moving
variable {G P B Γ M : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m : ℕ} {χ : Γ →* (ZMod m)ˣ}
  [AddCommGroup M] [Module (ZMod m) M] {ρ : Γ →* (M ≃ₗ[ZMod m] M)}
  {S : Finset P}
local notation "A" => ZMod m
local notation "Vd" => (M →ₗ[A] A)
local notation "Z" => tests X σ ρ χ S

def dualBoundaries (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (χ : Γ →* Aˣ) (S : Finset P) : Submodule A (tests X σ ρ χ S) where
  carrier := {η | ∃ e : Vd, ∀ x v, η.val x v = ev σ ρ χ x e v - e v}
  zero_mem' := ⟨0,by intros; simp [ev]⟩
  add_mem' := by
    rintro ψ η ⟨e,he⟩ ⟨f,hf⟩
    refine ⟨e+f,fun x v => ?_⟩
    change ψ.val x v + η.val x v = _
    rw [he,hf]
    simp only [ev,LinearMap.add_apply,mul_add]
    abel
  smul_mem' := by
    rintro a η ⟨e,he⟩
    refine ⟨a • e,fun x v => ?_⟩
    change a * η.val x v = _
    rw [he]
    simp only [ev,LinearMap.smul_apply,smul_eq_mul,mul_sub]
    rw [mul_left_comm]

abbrev dualH1 (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (χ : Γ →* Aˣ) (S : Finset P) :=
  tests X σ ρ χ S ⧸ dualBoundaries X σ ρ χ S

theorem dual_finite [Finite M] [NeZero m] (hf : Finite (dualH1 X σ ρ χ S)) : Finite Z := by
  let D := dualBoundaries X σ ρ χ S
  choose s hs using D.mkQ_surjective
  have H (η : Z) : ∃ e : Vd, ∀ x v,
      (η - s (D.mkQ η)).val x v = ev σ ρ χ x e v - e v :=
    (Submodule.Quotient.eq D).mp (hs _).symm
  choose e he using H
  let : Finite Vd := Finite.of_injective (fun f : Vd => (f : M → A)) LinearMap.coe_injective
  apply Finite.of_injective (fun η : Z => (D.mkQ η,e η))
  intro η ξ h
  obtain ⟨hq,heq⟩ := Prod.mk.inj h
  suffices η - s (D.mkQ η) = ξ - s (D.mkQ ξ) by
    rw [hq] at this
    exact sub_left_inj.mp this
  apply Subtype.ext
  funext x
  apply LinearMap.ext
  intro v
  rw [he,he,heq]

#print axioms dual_finite
end NewProof.Temporary.PT
end
