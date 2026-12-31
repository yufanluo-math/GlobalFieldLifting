module

public import SplitInertiaRealization
public import ActualAdicLocalField
public import ActualAdicPrimeToResidueRoots
public import GroundTheory.LocalFields.WildInertia
public import GroundTheory.LocalFields.AbstractLocalReciprocity.Frobenius

@[expose] public section


noncomputable section
set_option maxHeartbeats 1400000

open scoped Topology
open IsDedekindDomain IsLocalRing ValuativeRel GroundTheory.ProfCoh GroundTheory.LocalField
open GroundTheory.LocalField.Abstract

namespace LiftingAudit.ActualGroundTheoryInertiaComparison

open ActualAdicLocalField ActualAdicPrimeToResidueRoots ActualAdicWindowSeed
open ActualAdicUnramifiedQuotient SpectralAdicProlongation CompletionCutoutResidue

variable {A : Type} [CommRing A] [IsDedekindDomain A]
variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K]
variable (v : HeightOneSpectrum A) [Fintype (ResidueField (v.adicCompletionIntegers K))]

local notation "F" => v.adicCompletion K
local notation "Ω" => SeparableClosure F
local notation "G" => Gal(Ω/F)
local notation "k" => ResidueField (v.adicCompletionIntegers K)
local notation "w" => Valuation.valuationSubring (closureValuation K v)
local notation "κ" => ResidueField w
local notation "Frob" => FunctionFieldConstantFrobenius.arithmeticFrobenius k

local instance : IsNonarchimedeanLocalField F := isNonarchimedeanLocalField K v

local instance : Algebra k κ :=
  (baseResidueMap K v w (comap_closureValuation K v)).toAlgebra

omit [Fintype (ResidueField (v.adicCompletionIntegers K))] in
/-- The two definitions of integers on the base completion give
    the identical subring of that completion. -/
theorem base_integer_eq : (ValuativeRel.valuation F).integer =
    (v.adicCompletionIntegers K).toSubring := by
  ext z
  exact GroundTheory.Global.mem_valuationInteger_iff v z

def base_residue_equiv : 𝓀[F] ≃+* k := by
  apply ResidueField.mapEquiv
  change (ValuativeRel.valuation F).integer ≃+* (v.adicCompletionIntegers K).toSubring
  rw [base_integer_eq K v]

private theorem cast_ne_zero_residue {n : ℕ} (hn : (n : 𝓀[F]) ≠ 0) : (n : κ) ≠ 0 := by
  intro h
  apply hn
  apply (base_residue_equiv K v).injective
  rw [map_natCast, map_zero]
  apply (algebraMap k κ).injective
  rwa [map_natCast, map_zero]

/-- An actual Frobenius lift maps to 1 under the pinned local-field
    profinite-integer coordinate. -/
theorem unramifiedDegree_frobenius (φ : G) (hφ : residueQuotient K v φ = Frob) :
    unramifiedDegree F Ω φ = Multiplicative.ofAdd 1 := by
  apply (unramifiedDegree_eq_ofAdd_one_iff φ).2
  intro ξ hξ
  obtain ⟨n, hn, hp⟩ := (mem_unramifiedRoots_iff).mp hξ
  rw [Nat.card_congr (base_residue_equiv K v).toEquiv, Nat.card_eq_fintype_card]
  exact frobenius_acts_on_root_of_unity K v φ hφ n (cast_ne_zero_residue K v hn) ξ hp

theorem residue_kernel_le_inertiaGroup :
    (residueQuotient K v).ker ≤ inertiaGroup F Ω := by
  intro g hg
  rw [← show (unramifiedDegree F Ω).ker = inertiaGroup F Ω from ker_unramifiedDegree]
  apply MonoidHom.mem_ker.mpr
  apply (unramifiedDegree_eq_one_iff g).2
  intro ξ hξ
  obtain ⟨n, hn, hp⟩ := (mem_unramifiedRoots_iff).mp hξ
  exact inertia_fixes_root_of_unity K v ⟨g, hg⟩ n (cast_ne_zero_residue K v hn) ξ hp

private theorem profiniteInteger_generator :
    IsZHatGenerator (Multiplicative.ofAdd (1 : ℤ̂)) := by
  refine ⟨dense_zpowers_ofAdd_one, fun n hn => ?_⟩
  let f := (AddMonoidHom.toMultiplicative (ProfiniteInteger.proj ⟨n, hn⟩).toAddMonoidHom)
  have hc : Continuous f :=
    continuous_ofAdd.comp ((ProfiniteInteger.continuous_proj ⟨n, hn⟩).comp continuous_toAdd)
  exact ⟨f, (isOpen_discrete {1}).preimage hc, map_one (ProfiniteInteger.proj ⟨n, hn⟩)⟩

/-- The valuation-residue inertia in the manuscript model is literally
    the inertia group from the pinned maximal unramified field. -/
theorem residue_kernel_eq_inertiaGroup :
    (residueQuotient K v).ker = inertiaGroup F Ω := by
  apply le_antisymm (residue_kernel_le_inertiaGroup K v)
  obtain ⟨φ, hφ⟩ := exists_frobenius_preimage K v
  obtain ⟨s, hs, hsg, hsplit⟩ := section_through_frobenius K v φ hφ
  let f := (unramifiedDegree F Ω).comp s
  have hc : Continuous f := continuous_unramifiedDegree.comp hs
  have hF : f Frob = Multiplicative.ofAdd 1 := by
    change unramifiedDegree F Ω (s Frob) = _
    rw [hsg, unramifiedDegree_frobenius K v φ hφ]
  obtain ⟨t, ht, htg, htsplit⟩ := NativeProcyclicSection.exists_section f hc
    (Multiplicative.ofAdd 1) profiniteInteger_generator Frob hF
  have hsurj : Function.Surjective t := by
    have hr : IsClosed (Set.range t) := (isCompact_range ht).isClosed
    have hi : (Subgroup.zpowers Frob : Set _) ⊆ Set.range t := by
      rintro _ ⟨n, rfl⟩
      exact ⟨(Multiplicative.ofAdd 1)^n, by rw [map_zpow, htg]⟩
    exact fun x => closure_minimal hi hr (FunctionFieldConstantFrobenius.topologicalGenerator k x)
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [htsplit, htsplit] at he
    rw [he]
  intro g hg
  let z := SplitInertiaRealization.inertiaFactor (residueQuotient K v) s hsplit g
  have hz := (residue_kernel_le_inertiaGroup K v) z.property
  rw [← show (unramifiedDegree F Ω).ker = inertiaGroup F Ω from ker_unramifiedDegree] at hz hg
  have ht : f (residueQuotient K v g) = 1 := by
    simpa only [z, f, MonoidHom.comp_apply, SplitInertiaRealization.inertiaFactor_val, map_mul, map_inv,
      MonoidHom.mem_ker.mp hg, one_mul, inv_eq_one] using MonoidHom.mem_ker.mp hz
  exact MonoidHom.mem_ker.mpr (hf (ht.trans (map_one f).symm))

#print axioms base_integer_eq
#print axioms unramifiedDegree_frobenius
#print axioms residue_kernel_eq_inertiaGroup

end LiftingAudit.ActualGroundTheoryInertiaComparison
