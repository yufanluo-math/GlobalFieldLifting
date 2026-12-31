module

public import CompactDiagonalQuotientRepresentsAllFramedArtinPoints433
public import ArtinFramedResidualKernelIsPGroup433

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix

universe u

variable {S k G ι : Type u} [CommRing S] [Field k] [Finite k]
  [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]

/-- Any subgroup of the actual residual kernel killed by its finite p-group
readings is killed by every original continuous framed Artin lift. -/
theorem framedArtinLift_killsCommonLocalProPKernel433
    (p : ℕ) [Fact p.Prime] [CharP k p] (rS : S →+* k)
    (barρ : G →* GL ι k) (N : Subgroup barρ.ker)
    (common : ∀ (P : Type u) [Group P] [Finite P] (f : barρ.ker →* P),
      IsLocallyConstant f → IsPGroup p P → N ≤ f.ker)
    (A : FramedArtinTarget433 rS) (ρ : FramedArtinLift433 A barρ) :
    N.map barρ.ker.subtype ≤ ρ.val.ker := by
  let : Finite A.carrier := finite_artinFramedTarget433 A.residue A.ker_residue A.surj_residue
  let : Finite (GL ι A.carrier) :=
    Finite.of_injective (fun M : GL ι A.carrier => (M : Matrix ι ι A.carrier)) Units.val_injective
  let P := (GeneralLinearGroup.map (n := ι) A.residue).ker
  let f := (ρ.val.comp barρ.ker.subtype).codRestrict P (fun g => by
    change GeneralLinearGroup.map A.residue (ρ.val g.val) = 1
    exact (DFunLike.congr_fun ρ.property.2 g.val).trans g.property)
  let : DiscreteTopology (Matrix ι ι A.carrier) :=
    inferInstanceAs (DiscreteTopology (ι → ι → A.carrier))
  let : DiscreteTopology (GL ι A.carrier) := inferInstance
  have hρ : IsLocallyConstant ρ.val := (IsLocallyConstant.iff_continuous _).2 ρ.property.1
  have cf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro g
    have c₀ : IsLocallyConstant (ρ.val.comp barρ.ker.subtype) :=
      hρ.comp_continuous continuous_subtype_val
    exact ((IsLocallyConstant.iff_eventually_eq _).1 c₀ g).mono (fun x hx => Subtype.ext hx)
  have hP : IsPGroup p P :=
    artinFramedResidualKernel_isPGroup433 p A.residue A.ker_residue A.surj_residue
  rintro g ⟨x, hx, rfl⟩
  exact congrArg Subtype.val (show f x = 1 from common P f cf hP hx)

#print axioms framedArtinLift_killsCommonLocalProPKernel433

end LiftingCharZero.PadicFixedDeterminant
