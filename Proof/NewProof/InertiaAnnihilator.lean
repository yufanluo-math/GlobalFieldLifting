module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Duality in a finite-dimensional vector space, for an additive
family of functionals indexed by a possibly nonabelian group. -/
noncomputable section
namespace NewProof.Inertia
variable {p : ℕ} [Fact p.Prime] {V H : Type} [AddCommGroup V] [Module (ZMod p) V]
  [Finite V] [Group H]

theorem cancel_group (d : H → Module.Dual (ZMod p) V) (one : d 1 = 0)
    (mul : ∀ a b, d (a*b) = d a + d b) (e : Module.Dual (ZMod p) V)
    (zero : ∀ y, (∀ u, d u y = 0) → e y = 0) :
    ∃ u, ∀ y, e y + d u y = 0 := by
  let W₀ : AddSubgroup (Module.Dual (ZMod p) V) :=
    { carrier := Set.range d
      zero_mem' := ⟨1,one⟩
      add_mem' := by
        rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
        exact ⟨a*b,mul a b⟩
      neg_mem' := by
        rintro _ ⟨a,rfl⟩
        refine ⟨a⁻¹,eq_neg_of_add_eq_zero_left ?_⟩
        rw [← mul,inv_mul_cancel,one] }
  let : FiniteDimensional (ZMod p) V := Module.Finite.of_finite
  let W := AddSubgroup.toZModSubmodule p W₀
  have ht : -e ∈ W.dualAnnihilator.dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    intro ℓ hℓ
    obtain ⟨y,rfl⟩ := (Module.evalEquiv (ZMod p) V).surjective ℓ
    change -(e y) = 0
    rw [neg_eq_zero]
    exact zero y (fun u => (Submodule.mem_dualAnnihilator _).mp hℓ (d u) ⟨u,rfl⟩)
  rw [Subspace.dualAnnihilator_dualCoannihilator_eq] at ht
  obtain ⟨u,hu⟩ := (show -e ∈ Set.range d from ht)
  exact ⟨u,fun y => by rw [hu,LinearMap.neg_apply,add_neg_cancel]⟩

#print axioms cancel_group
end NewProof.Inertia
end
