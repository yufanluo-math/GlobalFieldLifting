module

public import TheActualWittCyclotomicAlgebraIsCompleteForItsUniformizer433
public import ACompleteAdicRingWithFiniteResidueIsCompactInItsOriginalTopology433

@[expose] public section


noncomputable section
namespace LiftingAudit
open IsLocalRing Filter
open scoped Topology
set_option Elab.async false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

variable (p : ℕ) [Fact p.Prime] (k E : Type*) [Field k] [Finite k] [CharP k p]
  [Field E] [Algebra (wittBaseField p k) E]
local notation "W" => WittVector p k
local notation "O" z:max => shiftedCyclotomicCoefficientAlgebra433 W E z
local notation "π" z:max => shiftedCyclotomicCoordinate433 W E z
local notation "J" z:max => Ideal.span ({π z} : Set (O z))

/-- Give the actual shifted-root algebra the topology used by continuous
local lifts, with its actual discrete residue and original Witt coordinates. -/
theorem theChosenWittCyclotomicLayerSuppliesTheTopologicalDataForLocalLifts433
    (z : E) (s : ℕ) (root : IsPrimitiveRoot z (p^(s+1))) :
    letI : Algebra W E := wittAlgebraOfExtension p k E
    letI : TopologicalSpace (O z) := (J z).adicTopology
    ∃ dvr : IsDiscreteValuationRing (O z),
      letI := dvr
      letI : TopologicalSpace (ResidueField (O z)) := ⊥
      CompactSpace (O z) ∧ T2Space (O z) ∧ TotallyDisconnectedSpace (O z) ∧
      Continuous (residue (O z)) ∧ maximalIdeal (O z) = J z ∧
      ∃ er : ResidueField (O z) ≃+* k,
        ∀ w : W, er (residue (O z) (algebraMap W (O z) w)) = WittVector.constantCoeff w := by
  letI : Algebra W E := wittAlgebraOfExtension p k E
  let A := O z
  let J₀ : Ideal A := J z
  letI : WithIdeal A := ⟨J₀⟩
  obtain ⟨dvr, hm, er, coeff⟩ :=
    theActualWittCyclotomicAlgebraIsADiscreteValuationRing433 p k E z s root
  letI := dvr
  letI : TopologicalSpace (ResidueField A) := ⊥
  letI : DiscreteTopology (ResidueField A) := ⟨rfl⟩
  letI : IsTopologicalRing (ResidueField A) := inferInstance
  letI : Finite (A ⧸ J₀) :=
    Finite.of_injective ((Ideal.quotEquivOfEq hm.symm).trans er)
      ((Ideal.quotEquivOfEq hm.symm).trans er).injective
  have fg : J₀.FG := ⟨{π z}, by simp [J₀]⟩
  have complete := theActualWittCyclotomicAlgebraIsCompleteForItsUniformizer433 p k E z s root
  obtain ⟨compact, sep⟩ := aCompleteAdicRingWithFiniteResidueIsCompactInItsOriginalTopology433
    J₀ fg complete
  have disconnected := anAdicHausdorffRingIsTotallyDisconnectedInItsOriginalTopology433 J₀ sep
  have residueContinuous : Continuous (residue A) := by
    apply continuous_of_continuousAt_zero (residue A).toAddMonoidHom
    change Tendsto (residue A) (𝓝 0) (𝓝 ((residue A) 0))
    rw [map_zero, nhds_discrete (ResidueField A), tendsto_pure]
    have openMax : IsOpen (maximalIdeal A : Set A) := by
      have openFirst := (isAdic_iff.mp (rfl : IsAdic J₀)).1 1
      rw [pow_one] at openFirst
      exact hm.symm ▸ openFirst
    filter_upwards [openMax.mem_nhds (Ideal.zero_mem (maximalIdeal A))] with x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact ⟨dvr, compact, sep, disconnected, residueContinuous, hm, er, coeff⟩

#print axioms theChosenWittCyclotomicLayerSuppliesTheTopologicalDataForLocalLifts433
end LiftingAudit
