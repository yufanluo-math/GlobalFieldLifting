module

public import GroundTheory.LocalFields.MaximalUnramifiedIntegers
public import GroundTheory.LocalFields.TameExtension
public import GroundTheory.LocalFields.WildInertia
public import Mathlib.FieldTheory.Minpoly.Field

@[expose] public section


/-! Transitive action on the roots of a uniformizer over the actual maximal
unramified field. This works for every chosen nonarchimedean local field
and separable closure. -/
noncomputable section
namespace LiftingAudit.MarkedToralNativeInertia
open IsLocalRing ValuativeRel Polynomial GroundTheory.LocalField
open scoped Polynomial
set_option Elab.async false
set_option maxHeartbeats 1500000
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension F Ω]
local notation "M" => maximalUnramifiedExtension F Ω
local notation "I" => inertiaGroup F Ω
/-- The uniformizer binomial stays Eisenstein over the actual maximal
    unramified field and hence is irreducible there. -/
theorem irreducible_uniformizer_binomial {π : 𝒪[F]} (hπ : Irreducible π)
    {n : ℕ} (hn : 0 < n) :
    Irreducible (X^n - C (algebraMap F M (π : F)) : M[X]) := by
  let a := algebraMap 𝒪[F] 𝒪[M] π
  have ha : Irreducible a := irreducible_algebraMap_uniformizer hπ
  have hmem : a ∈ maximalIdeal 𝒪[M] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ha.not_isUnit
  have hnot : a ∉ maximalIdeal 𝒪[M] ^ 2 := by
    rw [ha.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    intro hd
    have h := (_root_.pow_dvd_pow_iff ha.ne_zero ha.not_isUnit).mp (by simpa only [pow_one] using hd :
      a ^ 2 ∣ a ^ 1)
    omega
  let f : 𝒪[M][X] := X^n - C a
  have he : f.IsEisensteinAt (maximalIdeal 𝒪[M]) :=
    isEisensteinAt_X_pow_sub_C (maximalIdeal.isMaximal _).ne_top hn hmem hnot
  have hprim : f.IsPrimitive := (monic_X_pow_sub_C a hn.ne').isPrimitive
  have hirr := he.irreducible (maximalIdeal.isMaximal _).isPrime hprim
    (show 0 < f.natDegree by rw [show f = X^n - C a from rfl, natDegree_X_pow_sub_C]; exact hn)
  have hmap : Irreducible (f.map (algebraMap 𝒪[M] M)) :=
    hprim.irreducible_iff_irreducible_map_fraction_map.mp hirr
  simpa only [f, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C,
    show algebraMap 𝒪[M] M a = algebraMap F M (π : F) from rfl] using hmap

/-- Every two roots of the same uniformizer binomial are in the same
    orbit under the actual residue-kernel inertia. -/
theorem inertia_transitive_uniformizer_binomial {π : 𝒪[F]} (hπ : Irreducible π)
    {n : ℕ} (hn : 0 < n) (x y : Ω)
    (hx : x^n = algebraMap F Ω (π : F)) (hy : y^n = algebraMap F Ω (π : F)) :
    ∃ z : I, z.val x = y := by
  let f : M[X] := X^n - C (algebraMap F M (π : F))
  have hx' : aeval x f = 0 := by simp [f, hx, ← IsScalarTower.algebraMap_apply]
  have hy' : aeval y f = 0 := by simp [f, hy, ← IsScalarTower.algebraMap_apply]
  have hirr : Irreducible f := irreducible_uniformizer_binomial hπ hn
  have hmin : minpoly M x = f :=
    (minpoly.eq_of_irreducible_of_monic hirr hx' (monic_X_pow_sub_C _ hn.ne')).symm
  have hxalg : IsAlgebraic M x := ⟨f, hirr.ne_zero, hx'⟩
  let : IsGalois M Ω := IsGalois.tower_top_of_isGalois F M Ω
  obtain ⟨g, hg⟩ := minpoly.exists_algEquiv_of_root' hxalg (hmin.symm ▸ hy')
  let z := (IntermediateField.fixingSubgroupEquiv M).symm g
  exact ⟨z,hg⟩

omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω] in
theorem fixes_rootOfUnity (g : I) (m : ℕ) (hm : (m : 𝓀[F])≠0) (x : Ω) (hx : x^m=1) : g.val x=x :=
  (IntermediateField.mem_fixingSubgroup_iff M _).mp g.property x
    (unramifiedRoots_subset_maximalUnramifiedExtension ((mem_unramifiedRoots_iff (K := F)).2 ⟨m,hm,hx⟩))

#print axioms irreducible_uniformizer_binomial
#print axioms inertia_transitive_uniformizer_binomial
#print axioms fixes_rootOfUnity
end LiftingAudit.MarkedToralNativeInertia
