module

public import ResidualOrbitInduction

@[expose] public section


noncomputable section
set_option maxHeartbeats 2400000

namespace LiftingCharZero.CHT

open MulAction

variable {k G A W V : Type*} [CommRing k] [Group G] [MulAction G A]
variable [AddCommGroup W] [AddCommGroup V] [Module k W] [Module k V]
variable (ρ : G →* (V ≃ₗ[k] V)) (M : A → Submodule k V)
variable (a : A) (ι : W →ₗ[k] V)

local notation "H" => MulAction.stabilizer G a

/-- The translate by the literal coset representative has the original
submodule belonging to the actual translated index as its range. -/
theorem originalOrbitBlock_range (hι : LinearMap.range ι = M a)
    (hM : ∀ g x, (M x).map (ρ g).toLinearMap = M (g • x)) (j : G ⧸ H) :
    LinearMap.range (residualOrbitBlock H ρ ι j) = M ((actualInductionCosetFrame H).representatives j • a) := by
  rw [residualOrbitBlock, LinearMap.range_comp, hι, hM]

/-- The actual coset representatives enumerate the literal orbit of the
original chosen index. In particular the translated blocks inherit
independence from the original globally independent family. -/
theorem originalOrbitBlock_independent_and_span (hι : LinearMap.range ι = M a)
    (hM : ∀ g x, (M x).map (ρ g).toLinearMap = M (g • x)) (hDirect : iSupIndep M) :
    iSupIndep (fun j : G ⧸ H => LinearMap.range (residualOrbitBlock H ρ ι j)) ∧
    (⨆ j : G ⧸ H, LinearMap.range (residualOrbitBlock H ρ ι j)) =
      ⨆ x : MulAction.orbit G a, M x.1 := by
  let e := (MulAction.orbitEquivQuotientStabilizer G a).symm
  have he (j : G ⧸ H) : (e j).1 = (actualInductionCosetFrame H).representatives j • a := by
    let r := (actualInductionCosetFrame H).representatives j
    have hq : (QuotientGroup.mk r : G ⧸ H) = j := (actualInductionCosetFrame H).section_law j
    exact (congrArg (fun q : G ⧸ H => (e q).1) hq).symm.trans
      (MulAction.orbitEquivQuotientStabilizer_symm_apply (G := G) a r)
  have hr (j : G ⧸ H) : LinearMap.range (residualOrbitBlock H ρ ι j) = M (e j).1 :=
    (originalOrbitBlock_range ρ M a ι hι hM j).trans (congrArg M (he j).symm)
  simp only [hr]
  refine ⟨hDirect.comp (Subtype.val_injective.comp e.injective), ?_⟩
  exact e.surjective.iSup_comp (fun x => M x.1)

#print axioms originalOrbitBlock_range
#print axioms originalOrbitBlock_independent_and_span

end LiftingCharZero.CHT
