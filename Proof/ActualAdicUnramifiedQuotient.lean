module

public import AdicResidueAlgebraicClosure
public import ActualAdicArithmeticFrobenius
public import FunctionFieldConstantFrobenius

@[expose] public section


noncomputable section

open IsDedekindDomain IsLocalRing Filter Algebra
open scoped Topology

namespace LiftingAudit.ActualAdicUnramifiedQuotient

open CompletionCutoutResidue SpectralAdicProlongation AdicResidueMinpoly
open ActualAdicArithmeticFrobenius AdicResidueAlgebraicClosure

universe u

variable {A : Type u} [CommRing A] [IsDedekindDomain A]
variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
variable (v : HeightOneSpectrum A)

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "G" => Gal(Ω/F)
local notation "O" => v.adicCompletionIntegers K
local notation "k" => ResidueField O
local notation "w" => Valuation.valuationSubring (closureValuation K v)
local notation "κ" => ResidueField w
local notation "D" => ValuationSubring.decompositionSubgroup F w
local notation "g_D" => toDecomposition K v

local instance : Algebra k κ :=
  (baseResidueMap K v w (comap_closureValuation K v)).toAlgebra

variable [Fintype (ResidueField (v.adicCompletionIntegers K))]

/-- The algebraic residue extension is identified with the separable
    closure of the actual finite residue field. -/
def residueEquiv : κ ≃ₐ[k] SeparableClosure k := by
  let : IsAlgClosure k κ := ⟨residue_isAlgClosed K v, isAlgebraic_residue K v⟩
  let : Module.IsTorsionFree k (SeparableClosure k) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (algebraMap k (SeparableClosure k)).injective
  let : PerfectField (SeparableClosure k) := Algebra.IsAlgebraic.perfectField (K := k)
  let : IsSepClosed (SeparableClosure k) := IsSepClosure.sep_closed k
  let : IsAlgClosure k (SeparableClosure k) := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.equiv k κ (SeparableClosure k)

omit [Fintype (ResidueField (v.adicCompletionIntegers K))] in
/-- The actual residue action of the absolute local Galois group. -/
def residueAut : G →* Gal(κ/k) where
  toFun g := AlgEquiv.ofRingEquiv (f := MulSemiringAction.toRingAut D κ (g_D g))
    (residue_smul_algebraMap K v g)
  map_one' := by
    ext y
    change g_D 1 • y = y
    rw [map_one, one_smul]
  map_mul' g h := by
    ext y
    change g_D (g*h) • y = g_D g • (g_D h • y)
    rw [map_mul, mul_smul]

/-- The residue action on the actual local Galois group, with target
    the absolute Galois group of its actual finite residue field. -/
def residueQuotient : G →* Gal(SeparableClosure k/k) :=
  (residueEquiv K v).autCongr.toMonoidHom.comp (residueAut K v)

theorem residueQuotient_apply (g : G) (y : κ) :
    residueQuotient K v g (residueEquiv K v y) = residueEquiv K v (g_D g • y) := by
  change residueEquiv K v (g_D g • (residueEquiv K v).symm (residueEquiv K v y)) = _
  rw [AlgEquiv.symm_apply_apply]

/-- The residue action is continuous for the two actual Krull topologies. -/
theorem residueQuotient_continuous : Continuous (residueQuotient K v) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hU
  rw [map_one] at hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff k (SeparableClosure k) U).mp hU
  let : FiniteDimensional k E := hE
  let : Finite E := Module.finite_of_finite k
  let z : E → w := fun x => (residue_surjective ((residueEquiv K v).symm x.val)).choose
  have hz (x : E) : residue w (z x) = (residueEquiv K v).symm x.val :=
    (residue_surjective ((residueEquiv K v).symm x.val)).choose_spec
  let S := Set.range (fun x : E => (z x).val)
  let : Finite S := Set.finite_range _
  let L := IntermediateField.adjoin F S
  let : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine mem_of_superset (L.fixingSubgroup_isOpen.mem_nhds L.fixingSubgroup.one_mem) ?_
  intro g hg
  apply hEU
  change residueQuotient K v g ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  let y : E := ⟨x, hx⟩
  have hfix : g (z y).val = (z y).val :=
    (IntermediateField.mem_fixingSubgroup_iff L g).mp hg _
      (IntermediateField.subset_adjoin F S (Set.mem_range_self y))
  have hres : g_D g • residue w (z y) = residue w (z y) := by
    rw [← ResidueField.residue_smul]
    congr 1
    exact Subtype.ext hfix
  rw [hz] at hres
  have e := residueQuotient_apply K v g ((residueEquiv K v).symm x)
  have hres' : g_D g • (residueEquiv K v).symm x = (residueEquiv K v).symm x := hres
  rw [AlgEquiv.apply_symm_apply, hres', AlgEquiv.apply_symm_apply] at e
  exact e

/-- The kernel is exactly the actual inertia subgroup for the spectral
    valuation; this reads the same action used in the localized cutout. -/
theorem residueQuotient_eq_one_iff (g : G) :
    residueQuotient K v g = 1 ↔ g_D g ∈ ValuationSubring.inertiaSubgroup F w := by
  constructor
  · intro h
    change MulSemiringAction.toRingAut D κ (g_D g) = 1
    apply RingEquiv.ext
    intro y
    have e := residueQuotient_apply K v g y
    rw [h] at e
    exact (residueEquiv K v).injective e.symm
  · intro h
    apply AlgEquiv.ext
    intro y
    have hy := DFunLike.congr_fun
      (show MulSemiringAction.toRingAut D κ (g_D g) = 1 from h) ((residueEquiv K v).symm y)
    have e := residueQuotient_apply K v g ((residueEquiv K v).symm y)
    rw [AlgEquiv.apply_symm_apply] at e
    have hy' : g_D g • (residueEquiv K v).symm y = (residueEquiv K v).symm y := hy
    rw [e, hy', AlgEquiv.apply_symm_apply]
    rfl

/-- The constructed Frobenius in the actual local absolute group maps
    to the usual arithmetic Frobenius of the actual base residue. -/
theorem exists_frobenius_preimage :
    ∃ φ : G, residueQuotient K v φ = FunctionFieldConstantFrobenius.arithmeticFrobenius k := by
  obtain ⟨φ, hφ⟩ := exists_arithmetic_frobenius K v
  refine ⟨φ, ?_⟩
  apply AlgEquiv.ext
  intro y
  have e := residueQuotient_apply K v φ ((residueEquiv K v).symm y)
  rw [AlgEquiv.apply_symm_apply, hφ, map_pow, AlgEquiv.apply_symm_apply] at e
  simpa only [FunctionFieldConstantFrobenius.arithmeticFrobenius,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic] using e

theorem residueQuotient_surjective : Function.Surjective (residueQuotient K v) := by
  obtain ⟨φ, hφ⟩ := exists_frobenius_preimage K v
  have hclosed := (isCompact_range (residueQuotient_continuous K v)).isClosed
  have hincl : (Subgroup.zpowers (FunctionFieldConstantFrobenius.arithmeticFrobenius k) : Set _)
      ⊆ Set.range (residueQuotient K v) := by
    rintro _ ⟨n, rfl⟩
    exact ⟨φ^n, by rw [map_zpow, hφ]⟩
  have hdense := FunctionFieldConstantFrobenius.topologicalGenerator k
  have h := closure_minimal hincl hclosed
  exact fun x => h (hdense x)

#print axioms residueQuotient_continuous
#print axioms residueQuotient_eq_one_iff
#print axioms exists_frobenius_preimage
#print axioms residueQuotient_surjective

end LiftingAudit.ActualAdicUnramifiedQuotient
