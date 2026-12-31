module

public import SurjectiveResidualRepresentation
public import ActualGroupAlgebraIsotypicComparison
public import FiniteResidualMaschkeDecomposition

@[expose] public section


noncomputable section
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 500000
set_option quotPrecheck false

namespace LiftingCharZero.CHT

universe u

variable {k G V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V] [Finite V]
variable (ρ : G →* (V ≃ₗ[k] V)) (P : Subgroup G) (p : ℕ) [CharP k p]

local notation "Γ" => (ρ.comp P.subtype).range
local notation "rP" => constituentAsRepresentation (ρ.comp P.subtype)
local notation "X" => Representation.asModule rP
local notation "A" => MonoidAlgebra k P

/-- Maschke applies to the actual finite inertia matrix image. The
surjective map from original inertia identifies the two submodule
lattices, giving the simple family over the original group algebra. -/
theorem originalInertia_maschke_simple_decomposition (hord : ¬ p ∣ Nat.card Γ) :
    ∃ s : Finset (Submodule A X),
      (∀ a : s, IsSimpleModule A (a.val : Submodule A X)) ∧
      iSupIndep (fun a : s => a.val) ∧ (⨆ a : s, a.val) = ⊤ := by
  classical
  let : Finite (V ≃ₗ[k] V) := Finite.of_injective (fun e : V ≃ₗ[k] V => (e : V → V))
    LinearEquiv.coe_injective
  let : NeZero (Nat.card Γ : k) :=
    ⟨fun h => hord ((CharP.cast_eq_zero_iff k p (Nat.card Γ)).mp h)⟩
  let q : P →* Γ := (ρ.comp P.subtype).rangeRestrict
  let rΓ : Representation k Γ V := constituentAsRepresentation
    ((ρ.comp P.subtype).range.subtype)
  have hf : rΓ.comp q = rP := by
    apply MonoidHom.ext
    intro x
    rfl
  let : IsSemisimpleModule A X := by
    rw [← hf]
    exact semisimpleRepresentation_pullback_of_surjective q
      (MonoidHom.rangeRestrict_surjective (ρ.comp P.subtype)) rΓ
  let : Finite X := inferInstanceAs (Finite V)
  let : Finite (Submodule A X) :=
    Finite.of_injective (fun m : Submodule A X => (m : Set X)) SetLike.coe_injective
  obtain ⟨s, hD, hT, hS⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top A X
  let t := s.toFinite.toFinset
  have he : (↑t : Set (Submodule A X)) = s := Set.Finite.coe_toFinset _
  refine ⟨t, ?_, ?_, ?_⟩
  · intro a
    exact hS a.val (he ▸ a.prop)
  · have hi : sSupIndep (↑t : Set (Submodule A X)) := he.symm ▸ hD
    exact (sSupIndep_iff _).mp hi
  · have ht : sSup (↑t : Set (Submodule A X)) = ⊤ := he.symm ▸ hT
    rw [sSup_eq_iSup] at ht
    rw [iSup_subtype]
    exact ht

#print axioms originalInertia_maschke_simple_decomposition

end LiftingCharZero.CHT
