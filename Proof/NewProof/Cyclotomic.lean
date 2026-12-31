module
public import Mathlib

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Topology.Algebra.Group.OpenMapping
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! §2, Lemma 2.1. This self-contained proof uses the four cyclotomic and Krull calculations
from the accompanying project and the adic-topology argument of PadicWittCocycleCoefficients.
No number-field lifting theorem is imported. -/
noncomputable section

namespace NewProof.Cyclotomic

open Topology

variable (F K L : Type*) [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

def galoisRestrictScalarsHom : Gal(L/K) →* Gal(L/F) where
  toFun := AlgEquiv.restrictScalars F
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

theorem galoisRestrictScalars_open_image [FiniteDimensional F K]
    (U : Subgroup Gal(L/K)) (hU : IsOpen (U : Set Gal(L/K))) :
    IsOpen (U.map (galoisRestrictScalarsHom F K L) : Set Gal(L/F)) := by
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff K L (U : Set Gal(L/K))).mp
    (hU.mem_nhds U.one_mem)
  let E₀ : IntermediateField F L := E.restrictScalars F
  let : FiniteDimensional F E := FiniteDimensional.trans F K E
  let : FiniteDimensional F E₀ := by
    change FiniteDimensional F E
    infer_instance
  have hsub : (E₀.fixingSubgroup : Set Gal(L/F)) ⊆
      (U.map (galoisRestrictScalarsHom F K L) : Set Gal(L/F)) := by
    intro g hg
    have hfix := (IntermediateField.mem_fixingSubgroup_iff E₀ g).mp hg
    let g' : Gal(L/K) := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x =>
      hfix _ (show algebraMap K L x ∈ E from E.algebraMap_mem x)
    refine ⟨g', hEU ((IntermediateField.mem_fixingSubgroup_iff E g').mpr ?_), ?_⟩
    · intro x hx
      exact hfix x hx
    · exact AlgEquiv.ext fun _ => rfl
  exact Subgroup.isOpen_of_mem_nhds _ <|
    Filter.mem_of_superset (E₀.fixingSubgroup_isOpen.mem_nhds E₀.fixingSubgroup.one_mem) hsub

end NewProof.Cyclotomic

namespace NewProof.Cyclotomic

open scoped _root_.Cyclotomic

variable (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ L]
  [Normal ℚ L] [IsSepClosed L]

def rationalCyclotomicCharacter : Gal(L/ℚ) →* ℤ_[p]ˣ :=
  (cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut Gal(L/ℚ) L)

def rationalCyclotomicFiniteProjection (r : ℕ) : Gal(L/ℚ) →* (ZMod (p ^ r))ˣ :=
  (Units.map (PadicInt.toZModPow r).toMonoidHom).comp (rationalCyclotomicCharacter p L)

theorem rationalCyclotomicFiniteProjection_surjective (r : ℕ) :
    Function.Surjective (rationalCyclotomicFiniteProjection p L r) := by
  let n := p ^ r
  have hn : n ≠ 0 := pow_ne_zero r (Fact.out : p.Prime).ne_zero
  let : NeZero n := ⟨hn⟩
  let : NeZero (p : L) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  have hprim : ∀ i, HasEnoughRootsOfUnity L (p ^ i) := fun _ => inferInstance
  let E := IntermediateField.adjoin ℚ {x : L | ∃ m ∈ ({n} : Set ℕ), m ≠ 0 ∧ x ^ m = 1}
  let : Algebra ℚ E := IntermediateField.algebra' E
  let : @IsScalarTower ℚ E L Algebra.toSMul Algebra.toSMul Algebra.toSMul := E.isScalarTower_mid'
  let : IsCyclotomicExtension {n} ℚ E :=
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot {n} ℚ L fun m hm _ => by
      rw [Set.mem_singleton_iff.mp hm]
      exact (hprim r).prim
  let : IsGalois ℚ E := IsCyclotomicExtension.isGalois {n} ℚ E
  let e : Gal(E/ℚ) ≃* (ZMod n)ˣ :=
    IsCyclotomicExtension.autEquivPow E (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn))
  intro a
  obtain ⟨g, hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) L (e.symm a)
  refine ⟨g, Units.ext ?_⟩
  let ζ := IsCyclotomicExtension.zeta n ℚ E
  have hz : IsPrimitiveRoot ζ n := IsCyclotomicExtension.zeta_spec n ℚ E
  have hzL : IsPrimitiveRoot (ζ : L) n := hz.map_of_injective (f := E.val) E.val.injective
  have h1 : (e.symm a) ζ = ζ ^ a.val.val := by
    have hs := (hz.autToPow_spec ℚ (e.symm a)).symm
    change (e.symm a) ζ = ζ ^ (e (e.symm a)).val.val at hs
    simpa only [e.apply_symm_apply] using hs
  have h2 : g (ζ : L) = (ζ : L) ^ a.val.val := by
    have hh := congrArg (fun t : Gal(E/ℚ) => (t ζ : L)) hg
    rw [h1] at hh
    change algebraMap E L (g.restrictNormal E ζ) = algebraMap E L (ζ ^ a.val.val) at hh
    rwa [AlgEquiv.restrictNormal_commutes, map_pow] at hh
  have h3 := cyclotomicCharacter.spec (L := L) p (n := r)
    (MulSemiringAction.toRingAut Gal(L/ℚ) L g) (ζ : L) hzL.pow_eq_one
  apply ZMod.val_injective
  apply hzL.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact h3.symm.trans h2

end NewProof.Cyclotomic

namespace NewProof.Cyclotomic

open Set Topology

theorem image_openSubgroup_of_open_range {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [CompactSpace G] [T2Space H] (f : G →* H) (hf : Continuous f)
    (hRange : IsOpen (f.range : Set H)) (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    IsOpen (U.map f : Set H) := by
  let q := f.rangeRestrict
  have hq : Continuous q := hf.subtype_mk _
  have hsurj : Function.Surjective q := fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩
  let : CompactSpace f.range := isCompact_iff_compactSpace.mp (by
    change IsCompact (Set.range f)
    exact isCompact_range hf)
  have hqo := MonoidHom.isOpenMap_of_sigmaCompact q hsurj hq
  have he : IsOpenEmbedding (Subtype.val : f.range → H) := hRange.isOpenEmbedding_subtypeVal
  have hopen : IsOpenMap (fun g => f g) := he.isOpenMap.comp hqo
  exact hopen _ hU

theorem adic_open_units_contains_principal_powers {R : Type*} [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] (J : Ideal R) (hJ : IsAdic J)
    (hJac : J ≤ Ideal.jacobson ⊥)
    (U : Subgroup Rˣ) (hU : IsOpen (U : Set Rˣ)) {π : R} (hπ : π ∈ J) :
    ∃ n : ℕ, ∀ a ≥ n, ∃ x : Rˣ, x ∈ U ∧ (x : R) = 1 + π ^ a := by
  let : IsOpenUnits R := IsOpenUnits.of_isAdic hJ hJac
  let V : Set R := Units.val '' (U : Set Rˣ)
  have ho : IsOpen V := IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ hU
  have h1 : (1 : R) ∈ V := ⟨1, U.one_mem, rfl⟩
  obtain ⟨n, _, hn⟩ := (hJ.hasBasis_nhds (1 : R)).mem_iff.mp (ho.mem_nhds h1)
  refine ⟨n, fun a ha => ?_⟩
  have hπa : π ^ a ∈ J ^ n := J.pow_le_pow_right ha (Ideal.pow_mem_pow hπ a)
  obtain ⟨x, hx, hx'⟩ := hn ⟨π ^ a, hπa, rfl⟩
  exact ⟨x, hx, hx'⟩

end NewProof.Cyclotomic

namespace NewProof.Cyclotomic

variable (p : ℕ) [Fact p.Prime] (L : Type*) [Field L] [CharZero L] [Algebra ℚ L]
  [Normal ℚ L] [IsSepClosed L]

omit [CharZero L] [Normal ℚ L] [IsSepClosed L] in
theorem rationalCyclotomicCharacter_continuous : Continuous (rationalCyclotomicCharacter p L) :=
  cyclotomicCharacter.continuous p ℚ L

theorem rationalCyclotomicCharacter_surjective :
    Function.Surjective (rationalCyclotomicCharacter p L) := by
  let : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  intro u
  let f : Gal(L/ℚ) → ℤ_[p] := fun g => ↑(rationalCyclotomicCharacter p L g)
  have hf : Continuous f := Units.continuous_val.comp (rationalCyclotomicCharacter_continuous p L)
  have hcl : IsClosed (Set.range f) := (isCompact_range hf).isClosed
  have hu : (u : ℤ_[p]) ∈ closure (Set.range f) := by
    rw [Metric.mem_closure_range_iff]
    intro ε hε
    obtain ⟨r, hr⟩ := PadicInt.exists_pow_neg_lt p hε
    obtain ⟨g, hg⟩ := rationalCyclotomicFiniteProjection_surjective p L r
      (Units.map (PadicInt.toZModPow r).toMonoidHom u)
    have he : (PadicInt.toZModPow r) (f g) = (PadicInt.toZModPow r) u := congrArg Units.val hg
    refine ⟨g, lt_of_le_of_lt ?_ hr⟩
    rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, he, sub_self]
  rw [hcl.closure_eq] at hu
  obtain ⟨g, hg⟩ := hu
  exact ⟨g, Units.ext hg⟩

theorem rationalCyclotomicImage_open (U : Subgroup Gal(L/ℚ))
    (hU : IsOpen (U : Set Gal(L/ℚ))) :
    IsOpen (U.map (rationalCyclotomicCharacter p L) : Set ℤ_[p]ˣ) := by
  let : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  apply image_openSubgroup_of_open_range (rationalCyclotomicCharacter p L)
    (rationalCyclotomicCharacter_continuous p L) _ U hU
  rw [MonoidHom.range_eq_top.mpr (rationalCyclotomicCharacter_surjective p L),
    Subgroup.coe_top]
  exact isOpen_univ

end NewProof.Cyclotomic

namespace NewProof.Cyclotomic
open Topology
variable (p : ℕ) [Fact p.Prime]

theorem padicInt_isAdic_prime :
    IsAdic (Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p])) := by
  rw [isAdic_iff]
  have he (r : ℕ) : ((Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p]) ^ r : Ideal ℤ_[p]) : Set ℤ_[p]) =
      Metric.closedBall 0 ((p : ℝ) ^ (-(r : ℤ))) := by
    ext x
    rw [Ideal.span_singleton_pow]
    exact (PadicInt.norm_le_pow_iff_mem_span_pow x r).symm.trans
      (by rw [Metric.mem_closedBall, dist_zero_right])
  constructor
  · intro r
    rw [he]
    exact IsUltrametricDist.isOpen_closedBall _
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  · intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨r, hr⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨r, ?_⟩
    rw [he]
    intro x hx
    exact hball (lt_of_le_of_lt hx hr)

variable (K : Type*) [Field K] [NumberField K]

/-- The p-adic cyclotomic character on the Krull absolute Galois group. -/
def epsilon : Gal(AlgebraicClosure K/K) →* ℤ_[p]ˣ :=
  (cyclotomicCharacter (AlgebraicClosure K) p).comp
    (MulSemiringAction.toRingAut (Gal(AlgebraicClosure K/K)) (AlgebraicClosure K))

/-- Lemma 2.1, including the eventual values assertion with the exponent
universally quantified *after* fixing the open subgroup. -/
theorem lemma_2_1 (H : Subgroup (Gal(AlgebraicClosure K/K)))
    (hH : IsOpen (H : Set (Gal(AlgebraicClosure K/K)))) :
    IsOpen (H.map (epsilon p K) : Set ℤ_[p]ˣ) ∧
      ∃ b : ℕ, ∀ a ≥ b, ∃ g ∈ H, (epsilon p K g : ℤ_[p]) = 1 + (p : ℤ_[p]) ^ a := by
  let L := AlgebraicClosure K
  let : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ K L
  let : Normal ℚ L :=
    normal_iff.mpr fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  let f := galoisRestrictScalarsHom ℚ K L
  have h := rationalCyclotomicImage_open p L (H.map f)
    (galoisRestrictScalars_open_image ℚ K L H hH)
  rw [Subgroup.map_map] at h
  have he : (rationalCyclotomicCharacter p L).comp f = epsilon p K :=
    MonoidHom.ext fun _ => rfl
  rw [he] at h
  refine ⟨h, ?_⟩
  have hJ : Ideal.span ({(p : ℤ_[p])} : Set ℤ_[p]) ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top, PadicInt.maximalIdeal_eq_span_p]
  obtain ⟨b, hb⟩ := adic_open_units_contains_principal_powers _ (padicInt_isAdic_prime p) hJ
    (H.map (epsilon p K)) h (π := (p : ℤ_[p])) (Ideal.subset_span (Set.mem_singleton _))
  refine ⟨b, fun a ha => ?_⟩
  obtain ⟨u, ⟨g, hg, rfl⟩, hu⟩ := hb a ha
  exact ⟨g, hg, hu⟩

#print axioms lemma_2_1
end NewProof.Cyclotomic
end
