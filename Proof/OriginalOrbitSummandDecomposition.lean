module

public import OriginalOrbitBlockFamily

@[expose] public section


noncomputable section
set_option maxHeartbeats 3300000

namespace LiftingCharZero.CHT

open MulAction

variable {k G A V : Type*} [CommRing k] [Group G] [MulAction G A]
variable [AddCommGroup V] [Module k V]

local notation "OrbitTypes" => MulAction.orbitRel.Quotient G A

/-- The sum of the original submodules in a literal orbit of the original
group acting on the type index. -/
def originalOrbitSummand (M : A → Submodule k V) (o : OrbitTypes) : Submodule k V :=
  ⨆ a : A, ⨆ (_ : a ∈ o.orbit), M a

/-- A stable family permuted by the original group has its actual orbit
summands preserved by that group. -/
theorem originalOrbitSummand_preserved (M : A → Submodule k V) (ρ : G →* (V ≃ₗ[k] V))
    (hM : ∀ g a, (M a).map (ρ g).toLinearMap = M (g • a)) (o : OrbitTypes) (g : G) :
    (originalOrbitSummand M o).map (ρ g).toLinearMap ≤ originalOrbitSummand M o := by
  unfold originalOrbitSummand
  simp only [Submodule.map_iSup, hM]
  refine iSup_le fun a => iSup_le fun ha => ?_
  have hei : (Quotient.mk'' (g • a) : OrbitTypes) = Quotient.mk'' a :=
    Quotient.sound' (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)
  have hgo : g • a ∈ o.orbit := MulAction.orbitRel.Quotient.mem_orbit.mpr
    (hei.trans (MulAction.orbitRel.Quotient.mem_orbit.mp ha))
  exact le_iSup₂ (f := fun a (_ : a ∈ o.orbit) => M a) (g • a) hgo

/-- Regroup an actual independent spanning family into its original-group
orbits. The resulting orbit summands are again independent and span. -/
theorem originalOrbitSummand_direct (M : A → Submodule k V)
    (hi : iSupIndep M) (ht : (⨆ a, M a) = ⊤) :
    iSupIndep (originalOrbitSummand (G := G) M) ∧ (⨆ o : OrbitTypes, originalOrbitSummand M o) = ⊤ := by
  classical
  have hInt := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap M) hInt
  let c (a : A) : V →ₗ[k] M a := (DirectSum.component k A (fun i => ↥(M i)) a).comp e.symm.toLinearMap
  have hz (a : A) (o : OrbitTypes) (hao : a ∉ o.orbit) : originalOrbitSummand M o ≤ LinearMap.ker (c a) := by
    unfold originalOrbitSummand
    refine iSup_le fun i => iSup_le fun hio x hx => ?_
    have hia : i ≠ a := fun h => hao (h ▸ hio)
    exact hInt.ofBijective_coeLinearMap_of_mem_ne hia hx
  refine ⟨?_, ?_⟩
  · apply iSupIndep_def.mpr
    intro o
    rw [disjoint_iff]
    refine le_antisymm (fun x hx => ?_) bot_le
    change x = 0
    apply e.symm.injective
    rw [map_zero]
    apply DFinsupp.ext
    intro a
    change c a x = 0
    by_cases ha : a ∈ o.orbit
    · have hK : (⨆ (o') (_ : o' ≠ o), originalOrbitSummand M o') ≤ LinearMap.ker (c a) := by
        refine iSup_le fun o' => iSup_le fun hne => hz a o' fun ha' => ?_
        exact hne ((MulAction.orbitRel.Quotient.mem_orbit.mp ha').symm.trans
          (MulAction.orbitRel.Quotient.mem_orbit.mp ha))
      exact hK hx.2
    · exact hz a o ha hx.1
  · apply le_antisymm le_top
    rw [← ht]
    apply iSup_le
    intro a
    let o : OrbitTypes := Quotient.mk'' a
    have ho : a ∈ o.orbit := MulAction.orbitRel.Quotient.mem_orbit.mpr rfl
    exact (le_iSup₂ (f := fun i (_ : i ∈ o.orbit) => M i) a ho).trans (le_iSup (originalOrbitSummand M) o)

#print axioms originalOrbitSummand_preserved
#print axioms originalOrbitSummand_direct

end LiftingCharZero.CHT
