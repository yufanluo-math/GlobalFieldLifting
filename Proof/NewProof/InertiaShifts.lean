module
public import Mathlib.Data.Fintype.BigOperators

public import NewProof.InertiaTests

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Realization of the full annihilator of inflation by shifts in ker D.
No independence of the different cocycle extensions is required. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => M →ₗ[A] A

local notation "Y" => (tests X σ ρ χ S)


def shift (X : Sites G P B) (σ : G →* Γ) (ρ : Γ →* (M ≃ₗ[A] M))
    (χ : Γ →* Aˣ) (S : Finset P) (D : G →* J) (v : I → M) (h : I → D.ker) :
    Module.Dual A (tests X σ ρ χ S) :=
  ∑ i, atElement X σ ρ χ S (h i) (v i)

theorem shift_apply (v : I → M) (h : I → D.ker) (η : Y) :
    shift X σ ρ χ S D v h η = ∑ i, η.val (h i) (v i) := by
  rw [shift,LinearMap.sum_apply]
  rfl

theorem shift_one (v : I → M) : shift X σ ρ χ S D v 1 = 0 := by
  apply LinearMap.ext
  intro η
  rw [shift_apply,LinearMap.zero_apply]
  exact sum_eq_zero (fun i _ => by
    change η.val 1 (v i) = 0
    rw [(on_kernel η).one,LinearMap.zero_apply])

theorem shift_mul (le : D.ker ≤ σ.ker) (v : I → M) (a b : I → D.ker) :
    shift X σ ρ χ S D v (a*b) =
      shift X σ ρ χ S D v a + shift X σ ρ χ S D v b := by
  apply LinearMap.ext
  intro η
  rw [LinearMap.add_apply,shift_apply,shift_apply,shift_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change η.val ((a i : G)*(b i : G)) _ = _
  rw [right_kernel η (show σ (a i) = 1 from le (a i).property),LinearMap.add_apply]

theorem shift_annihilator (le : D.ker ≤ σ.ker)
    (v : I → M) (span : Submodule.span A (Set.range v) = ⊤) (η : Y)
    (h : ∀ x, shift X σ ρ χ S D v x η = 0) : Inflated D η.val := by
  classical
  apply (inflated_iff le η).mpr
  intro a
  have ev (i : I) : η.val a (v i) = 0 := by
    let x : I → D.ker := fun j => if j = i then a else 1
    have hh := h x
    rw [shift_apply,Fintype.sum_eq_single i] at hh
    · simpa [x] using hh
    · intro j hj
      have eq : (x j : G) = 1 := by simp [x,hj]
      rw [eq,(on_kernel η).one,LinearMap.zero_apply]
  have hker : Submodule.span A (Set.range v) ≤ LinearMap.ker (η.val a) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ev i
  rw [span] at hker
  exact LinearMap.ker_eq_top.mp (top_unique hker)

theorem prescribed_shifts [Fact p.Prime] [Finite (tests X σ ρ χ S)]
    (le : D.ker ≤ σ.ker)
    (v : I → M) (span : Submodule.span A (Set.range v) = ⊤)
    (e : Module.Dual A (tests X σ ρ χ S)) (zero : ∀ η, Inflated D η.val → e η = 0) :
    ∃ h : I → D.ker, ∀ η : Y, e η + ∑ i, η.val (h i) (v i) = 0 := by
  obtain ⟨h,hh⟩ := cancel_group (shift X σ ρ χ S D v) (shift_one v)
    (shift_mul le v) e (fun η hy => zero η (shift_annihilator le v span η hy))
  exact ⟨h,fun η => by rw [← shift_apply]; exact hh η⟩

#print axioms shift_annihilator
#print axioms prescribed_shifts
end NewProof.Inertia
end
