module

public import ActualInertiaMaschkeDecomposition

@[expose] public section


noncomputable section
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 430000
set_option quotPrecheck false

namespace LiftingCharZero.CHT

universe u

variable {k G V : Type u} [Field k] [Group G] [AddCommGroup V] [Module k V] [Module.Finite k V]
variable (ρ : G →* (V ≃ₗ[k] V)) (P : Subgroup G) (p : ℕ) [CharP k p]

local notation "Γ" => (ρ.comp P.subtype).range
local notation "rP" => constituentAsRepresentation (ρ.comp P.subtype)
local notation "X" => Representation.asModule rP
local notation "A" => MonoidAlgebra k P

/-- The original inertia action splits with finitely many actual
simple summands over a finite-dimensional coefficient space, including
after extension to an algebraic closure. Only the inertia image
itself is required to be finite. -/
theorem finite_dimensional_inertia_maschke [Finite (ρ.comp P.subtype).range]
    (hord : ¬ p ∣ Nat.card Γ) :
    ∃ s : Finset (Submodule A X),
      (∀ a : s, IsSimpleModule A (a.val : Submodule A X)) ∧
      iSupIndep (fun a : s => a.val) ∧ (⨆ a : s, a.val) = ⊤ := by
  classical
  let : NeZero (Nat.card Γ : k) :=
    ⟨fun h => hord ((CharP.cast_eq_zero_iff k p (Nat.card Γ)).mp h)⟩
  let q : P →* Γ := (ρ.comp P.subtype).rangeRestrict
  let rΓ : Representation k Γ V := constituentAsRepresentation ((ρ.comp P.subtype).range.subtype)
  have hf : rΓ.comp q = rP := by
    apply MonoidHom.ext
    intro x
    rfl
  letI : IsSemisimpleModule A X := by
    rw [← hf]
    exact semisimpleRepresentation_pullback_of_surjective q
      (MonoidHom.rangeRestrict_surjective (ρ.comp P.subtype)) rΓ
  let e := Representation.asModuleEquiv rP
  letI : Module.Finite k X := Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  letI : IsNoetherian A X := isNoetherian_of_tower k (inferInstanceAs (IsNoetherian k X))
  obtain ⟨s, hD, hT, hS⟩ := IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top A X
  letI : Finite s := WellFoundedGT.finite_of_iSupIndep ((sSupIndep_iff s).mp hD)
    (fun a => (isSimpleModule_iff_isAtom.mp (hS a.val a.property)).1)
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

#print axioms finite_dimensional_inertia_maschke

end LiftingCharZero.CHT
