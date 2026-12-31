module

public import AdicResidueMinpoly
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Topology.Compactness.Compact

@[expose] public section


noncomputable section

open IsDedekindDomain IsLocalRing Filter
open scoped Topology

namespace LiftingAudit.ActualAdicArithmeticFrobenius

open CompletionCutoutResidue SpectralAdicProlongation AdicResidueMinpoly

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

/-- The residue action is linear over the actual base residue field. -/
theorem residue_smul_algebraMap (g : G) (a : k) :
    g_D g • algebraMap k κ a = algebraMap k κ a := by
  obtain ⟨b, rfl⟩ := residue_surjective a
  change g_D g • residue w (baseMap K v w (comap_closureValuation K v) b) =
    residue w (baseMap K v w (comap_closureValuation K v) b)
  rw [← ResidueField.residue_smul]
  congr 1
  exact Subtype.ext (g.commutes (b : F))

def residueAlgAction (g : G) : κ →ₐ[k] κ where
  toRingHom := (MulSemiringAction.toRingAut D κ (g_D g)).toRingHom
  commutes' := residue_smul_algebraMap K v g

/-- One residue value of the actual Galois action cuts out a closed set
    in the absolute local Galois group with its Krull topology. -/
theorem closed_residue_fiber (y z : κ) : IsClosed {g : G | g_D g • y = z} := by
  obtain ⟨x, rfl⟩ := residue_surjective y
  let E := IntermediateField.adjoin F {x.val}
  let : FiniteDimensional F E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  let H := E.fixingSubgroup
  have hopen : IsOpen (H : Set G) := E.fixingSubgroup_isOpen
  have hfix (g : G) (hg : g ∈ H) : g_D g • residue w x = residue w x := by
    rw [← ResidueField.residue_smul]
    congr 1
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff E g).mp hg _
      (IntermediateField.subset_adjoin F _ (Set.mem_singleton _))
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  have hs : ((Homeomorph.mulLeft g) '' (H : Set G)) ∈ 𝓝 g :=
    ((Homeomorph.mulLeft g).isOpenMap _ hopen).mem_nhds ⟨1, H.one_mem, by simp⟩
  refine mem_of_superset hs ?_
  rintro _ ⟨t, ht, rfl⟩
  change ¬ g_D (g * t) • residue w x = z
  rw [map_mul, mul_smul, hfix t ht]
  exact hg

private theorem finite_frobenius_agreement [Fintype k] (S : Finset κ) :
    ∃ g : G, ∀ y ∈ S, g_D g • y = y ^ Fintype.card k := by
  let : Algebra.IsAlgebraic k κ := isAlgebraic_residue K v
  let E := IntermediateField.adjoin k (S : Set κ)
  let : Finite (S : Set κ) := S.finite_toSet
  let : FiniteDimensional k E :=
    IntermediateField.finiteDimensional_adjoin
      (fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_bot k E
  have hgen : E = IntermediateField.adjoin k {α.val} := by
    symm
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congrArg IntermediateField.lift hα
  let frob := FiniteField.frobeniusAlgHom k κ
  obtain ⟨p, _, hp, hroots⟩ := exists_conjugate_polynomial K v α.val
  have heval : Polynomial.aeval (frob α.val) p = 0 := by
    rw [Polynomial.aeval_algHom_apply, hp, map_zero]
  obtain ⟨g, hg⟩ := hroots (frob α.val) heval
  have heq : (residueAlgAction K v g).comp E.val = frob.comp E.val := by
    apply IntermediateField.algHom_ext_of_eq_adjoin k hgen
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact hg
  refine ⟨g, fun y hy => ?_⟩
  let yE : E := ⟨y, IntermediateField.subset_adjoin _ _ hy⟩
  exact DFunLike.congr_fun heq yE

/-- There is one element of the actual absolute local Galois group
    inducing the arithmetic norm-power map on the whole residue field
    of the chosen separable closure. -/
theorem exists_arithmetic_frobenius [Fintype k] :
    ∃ g : G, ∀ y : κ, g_D g • y = y ^ Fintype.card k := by
  classical
  let T (S : Finset κ) : Set G := {g | ∀ y ∈ S, g_D g • y = y ^ Fintype.card k}
  have hclosed (S : Finset κ) : IsClosed (T S) := by
    have h : T S = ⋂ y ∈ (S : Set κ), {g : G | g_D g • y = y ^ Fintype.card k} := by
      ext g
      simp [T]
    rw [h]
    exact isClosed_biInter fun y _ => closed_residue_fiber K v y _
  have hdir : Directed (· ⊇ ·) T := by
    intro S S'
    exact ⟨S ∪ S', fun _ h y hy => h y (Finset.mem_union_left _ hy),
      fun _ h y hy => h y (Finset.mem_union_right _ hy)⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T hdir
    (finite_frobenius_agreement K v) (fun S => (hclosed S).isCompact) hclosed
  exact ⟨g, fun y => Set.mem_iInter.mp hg {y} y (Finset.mem_singleton_self y)⟩

#print axioms residue_smul_algebraMap
#print axioms closed_residue_fiber
#print axioms exists_arithmetic_frobenius

end LiftingAudit.ActualAdicArithmeticFrobenius
