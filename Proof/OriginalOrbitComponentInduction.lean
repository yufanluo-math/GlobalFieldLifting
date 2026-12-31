module

public import OriginalOrbitSummandDecomposition

@[expose] public section


noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 400000

namespace LiftingCharZero.CHT

variable {k G V T : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable [MulAction G T]
variable (ρ : G →* (V ≃ₗ[k] V)) (S : T → Submodule k V)
variable (hS : ∀ g t, (S t).map (ρ g).toLinearMap = S (g • t))

/-- Restrict the original representation to a genuinely stable
submodule. The restricted operator is the literal original operator. -/
def stableResidualSubmoduleAction (U : Submodule k V)
    (hU : ∀ g, U.map (ρ g).toLinearMap ≤ U) : G →* (U ≃ₗ[k] U) where
  toFun g := (ρ g).ofSubmodules U U (le_antisymm (hU g) (by
    intro x hx
    refine ⟨ρ g⁻¹ x, hU g⁻¹ ⟨x, hx, rfl⟩, ?_⟩
    change (ρ g * ρ g⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl))
  map_one' := by
    ext x
    change ρ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change ρ (g * h) x.val = (ρ g * ρ h) x.val
    rw [map_mul]

/-- The actual original-space summand belonging to the orbit of the
chosen original inertia type. -/
abbrev originalOrbitComponent (a : T) : Submodule k V :=
  originalOrbitSummand (G := G) S (Quotient.mk'' a)

local notation "Uₒ[" a "]" => originalOrbitComponent (G := G) S a

/-- The original action on one actual invariant orbit summand. -/
def originalOrbitComponentAction (a : T) : G →* (Uₒ[a] ≃ₗ[k] Uₒ[a]) :=
  stableResidualSubmoduleAction ρ (Uₒ[a])
    (originalOrbitSummand_preserved S ρ hS (Quotient.mk'' a))

/-- The inclusion of the chosen original isotypic block in its actual
orbit summand. -/
def originalOrbitComponentBlock (a : T) : S a →ₗ[k] Uₒ[a] :=
  Submodule.inclusion (le_iSup₂ (f := fun t
    (_ : t ∈ MulAction.orbitRel.Quotient.orbit (Quotient.mk'' a : MulAction.orbitRel.Quotient G T)) => S t)
    a (MulAction.orbitRel.Quotient.mem_orbit.mpr rfl))

theorem originalOrbitComponentBlock_injective (a : T) :
    Function.Injective (originalOrbitComponentBlock (G := G) S a) := by
  intro x y h
  exact Subtype.ext (congrArg (fun u : Uₒ[a] => u.val) h)

/-- The orbit summand itself is genuinely induced from the actual
stabilizer and actual block. The original coset translates are
independent and span it, without a separate spanning assumption. -/
theorem originalOrbitComponent_blocks_direct (hD : iSupIndep S) (a : T) :
    let H := MulAction.stabilizer G a
    let B := fun j : G ⧸ H => LinearMap.range (residualOrbitBlock H
      (originalOrbitComponentAction ρ S hS a) (originalOrbitComponentBlock S a) j)
    iSupIndep B ∧ (⨆ j, B j) = ⊤ := by
  intro H B
  let A := fun j : G ⧸ H => LinearMap.range (residualOrbitBlock H ρ (S a).subtype j)
  have hMap (j : G ⧸ H) : (B j).map (Uₒ[a]).subtype = A j := by
    change (LinearMap.range _).map (Uₒ[a]).subtype = LinearMap.range _
    rw [← LinearMap.range_comp]
    rfl
  obtain ⟨hDA, hTA⟩ :=
    originalOrbitBlock_independent_and_span ρ S a (S a).subtype (Submodule.range_subtype _) hS hD
  change (⨆ j, A j) = (⨆ x : MulAction.orbit G a, S x.val) at hTA
  have hU : (⨆ x : MulAction.orbit G a, S x.val) = Uₒ[a] := by
    unfold originalOrbitComponent originalOrbitSummand
    rw [MulAction.orbitRel.Quotient.orbit_mk, iSup_subtype]
  have hj := Submodule.map_injective_of_injective (f := (Uₒ[a]).subtype) (Uₒ[a]).subtype_injective
  refine ⟨?_, ?_⟩
  · intro i
    apply disjoint_iff.mpr
    apply hj
    have hM : (⨆ j, ⨆ (_ : j ≠ i), B j).map (Uₒ[a]).subtype =
        ⨆ j, ⨆ (_ : j ≠ i), A j := by simp only [Submodule.map_iSup, hMap]
    have hle : ((B i) ⊓ (⨆ j, ⨆ (_ : j ≠ i), B j)).map (Uₒ[a]).subtype ≤
        A i ⊓ (⨆ j, ⨆ (_ : j ≠ i), A j) := by
      rw [← hMap i, ← hM]
      exact le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
    rw [Submodule.map_bot]
    exact le_antisymm (hle.trans (disjoint_iff.mp (hDA i)).le) bot_le
  · apply hj
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    simp only [hMap]
    exact hTA.trans hU

#print axioms stableResidualSubmoduleAction
#print axioms originalOrbitComponentBlock_injective
#print axioms originalOrbitComponent_blocks_direct

end LiftingCharZero.CHT
