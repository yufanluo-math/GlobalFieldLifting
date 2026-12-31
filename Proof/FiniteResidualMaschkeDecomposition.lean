module

public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RepresentationTheory.Basic

@[expose] public section


noncomputable section

namespace LiftingCharZero.CHT

universe u

variable {k Γ V : Type u} [Field k] [Group Γ] [Fintype Γ]
variable [AddCommGroup V] [Module k V] [Finite V]

/-- An actual finite prime-to-p inertia representation has a finite
independent family of simple submodules whose sum is the whole
residual module. The structure is the actual group algebra action
attached to the given representation. -/
theorem finite_residual_maschke_simple_decomposition
    (p : ℕ) [CharP k p] (ρ : Representation k Γ V)
    (coprime : ¬p ∣ Fintype.card Γ) :
    ∃ s : Set (Submodule (MonoidAlgebra k Γ) ρ.asModule),
      s.Finite ∧ sSupIndep s ∧ sSup s = ⊤ ∧ ∀ m ∈ s, IsSimpleModule (MonoidAlgebra k Γ) m := by
  let : NeZero (Nat.card Γ : k) := ⟨fun h => coprime (by
    rw [← Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff k p (Nat.card Γ)).mp h)⟩
  let : Finite ρ.asModule := inferInstanceAs (Finite V)
  let : Finite (Submodule (MonoidAlgebra k Γ) ρ.asModule) :=
    Finite.of_injective (fun m : Submodule (MonoidAlgebra k Γ) ρ.asModule => (m : Set ρ.asModule))
      SetLike.coe_injective
  obtain ⟨s, hs, top, simple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top (MonoidAlgebra k Γ) ρ.asModule
  exact ⟨s, s.toFinite, hs, top, simple⟩

#print axioms finite_residual_maschke_simple_decomposition

end LiftingCharZero.CHT
