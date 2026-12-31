module

public import NewProof.InertiaAnnihilator
public import NewProof.MovingTransfer

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The old tests of Lemma 5.1 are actual continuous cocycles. Working
before quotienting by coboundaries retains the needed evaluations.
The elementary inflation-restriction argument is given explicitly. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => M →ₗ[A] A


def tests (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (χ : Γ →* Aˣ) (S : Finset P) : Submodule A (G → Vd) where
  carrier := {ψ | IsLocallyConstant ψ ∧
    (∀ x y v, ψ (x*y) v = ψ x v + (χ (σ x) : A) * ψ y (ρ (σ x)⁻¹ v)) ∧ Unram X S ψ}
  zero_mem' := ⟨IsLocallyConstant.const _,by intros; simp,fun _ _ _ _ => rfl⟩
  add_mem' := by
    intro ψ η h k
    refine ⟨lc_pair h.1 k.1 (· + ·),?_,?_⟩
    · intro x y v
      simp only [Pi.add_apply,LinearMap.add_apply,h.2.1,k.2.1,mul_add]
      abel
    · intro t ht g hg
      rw [Pi.add_apply,h.2.2 t ht _ hg,k.2.2 t ht _ hg,add_zero]
  smul_mem' := by
    intro a ψ h
    refine ⟨lc_pair h.1 h.1 (fun x _ => a • x),?_,?_⟩
    · intro x y v
      simp only [Pi.smul_apply,LinearMap.smul_apply,h.2.1,smul_eq_mul]
      ring
    · intro t ht g hg
      rw [Pi.smul_apply,h.2.2 t ht _ hg,smul_zero]

local notation "Y" => (tests X σ ρ χ S)

theorem on_kernel (η : Y) : OnKernel σ η.val := by
  intro x y hx _
  apply LinearMap.ext
  intro v
  simp [η.property.2.1,hx]

theorem right_kernel (η : Y) {x : G} (hx : σ x = 1) (y : G) :
    η.val (x*y) = η.val x + η.val y := by
  apply LinearMap.ext
  intro v
  simp [η.property.2.1,hx]

def Inflated (D : G →* J) (η : G → Vd) : Prop :=
  ∃ f : J → Vd, ∀ g, η g = f (D g)

theorem inflated_iff (le : D.ker ≤ σ.ker) (η : Y) :
    Inflated D η.val ↔ ∀ h : D.ker, η.val h = 0 := by
  constructor
  · rintro ⟨f,hf⟩ h
    have h1 : D h = 1 := h.property
    exact (hf h).trans (by rw [h1,← map_one D,← hf,(on_kernel η).one])
  · intro h
    classical
    let s (x : J) := if u : x ∈ D.range then Classical.choose (show ∃ g, D g = x from u) else 1
    have hs (x : G) : D (s (D x)) = D x := by
      have hx : D x ∈ D.range := ⟨x,rfl⟩
      unfold s
      rw [dif_pos hx]
      exact Classical.choose_spec (show ∃ g, D g = D x from hx)
    refine ⟨fun j => η.val (s j),?_⟩
    intro g
    let a := s (D g)
    have mem : g * a⁻¹ ∈ D.ker := by
      change D _ = 1
      rw [map_mul,map_inv,show D a = D g from hs _,mul_inv_cancel]
    have ev := right_kernel η (show σ (g*a⁻¹) = 1 from le mem) a
    rw [inv_mul_cancel_right,show η.val (g*a⁻¹) = 0 from h ⟨_,mem⟩,zero_add] at ev
    exact ev

/-- Test at an actual element of the old Galois group, paired with
the specified kernel vector. -/
def atElement (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (χ : Γ →* Aˣ) (S : Finset P) (g : G) (v : M) : Module.Dual A (tests X σ ρ χ S) where
  toFun η := η.val g v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

#print axioms inflated_iff
end NewProof.Inertia
end
