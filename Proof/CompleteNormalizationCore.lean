module

public import Mathlib
public import ReciprocityTheory.ReductiveGroups.ArithmeticGeometry.HeightTheory.FiniteAlgebraLocalCompletion
public import Development.AbelianVarietyTheory.Proofs.FoundationProofs.RangeAlgebraMapEqIInfDiscreteValuationSubring

@[expose] public section


/-! The finite normalization of a complete DVR. These declarations were
extracted from `IsDiscreteValuationRingIntegralClosure.lean` in the
published Lean upstream commit `40e56bab026552e089d7afcfeff08d2defb9c005`.
The unrelated formal-isogeny imports and later sections have been omitted. -/

noncomputable section

open IsLocalRing MvPowerSeries

namespace GlobalTheory.FormalIsogeny

section Nakayama

theorem finite_of_finite_quotient_smul_top {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (I : Ideal A) [IsPrecomplete I A] [IsHausdorff I M]
    [Module.Finite A (M ⧸ (I • ⊤ : Submodule A M))] : Module.Finite A M := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := M ⧸ (I • ⊤ : Submodule A M))
  choose m hm using fun i => Submodule.Quotient.mk_surjective _ (g i)
  have : IsPrecomplete I (Fin n → A) := by
    refine ⟨fun u hu => ?_⟩
    have h1 : ∀ i, ∃ L : A, ∀ k, u k i ≡ L [SMOD (I ^ k • ⊤ : Submodule A A)] := fun i =>
      IsPrecomplete.prec' (fun k => u k i) fun {a b} hab => by
        have := Submodule.mem_map_of_mem (f := LinearMap.proj (R := A) (φ := fun _ => A) i)
          (SModEq.sub_mem.1 (hu hab))
        rw [Submodule.map_smul''] at this
        exact SModEq.sub_mem.2 (Submodule.smul_mono le_rfl le_top this)
    choose L hL using h1
    refine ⟨L, fun k => SModEq.sub_mem.2 ?_⟩
    rw [← Finset.univ_sum_single (u k - L)]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h2 : u k i - L i ∈ I ^ k := by simpa using SModEq.sub_mem.1 (hL i k)
    have h3 : (Pi.single i ((u k - L) i) : Fin n → A) = (u k i - L i) • Pi.single i 1 := by
      rw [← Pi.single_smul']; simp
    rw [h3]
    exact Submodule.smul_mem_smul h2 trivial
  refine Module.Finite.of_surjective (Fintype.linearCombination A m)
    (surjective_of_mkQ_comp_surjective (I := I) ?_)
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hg, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨Pi.single i 1, by simp [hm]⟩

theorem finite_of_finite_quotient_map {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I : Ideal A) [IsPrecomplete I A] [IsHausdorff (I.map (algebraMap A B)) B]
    [Module.Finite A (B ⧸ I.map (algebraMap A B))] : Module.Finite A B := by
  have : IsHausdorff I B := IsHausdorff.map_algebraMap_iff.1 ‹_›
  have : Module.Finite A (B ⧸ (I • ⊤ : Submodule A B)) := by
    rw [Ideal.smul_top_eq_map]
    exact .equiv (Submodule.Quotient.restrictScalarsEquiv A (I.map (algebraMap A B))).symm
  exact finite_of_finite_quotient_smul_top I

theorem isPrecomplete_of_pow_le {A : Type*} [CommRing A] {I J : Ideal A} (hJ : J ≤ I) {e : ℕ}
    (he : I ^ e ≤ J) [IsPrecomplete J A] : IsPrecomplete I A := by
  refine ⟨fun u hu => ?_⟩
  have he' : ∀ n, I ^ ((e + 1) * n) ≤ J ^ n := fun n => by
    rw [pow_mul]
    exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right e.le_succ).trans he) n
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := J) (fun n => u ((e + 1) * n)) fun {m n} hmn =>
    (hu (Nat.mul_le_mul_left _ hmn)).mono (Submodule.smul_mono_left (he' m))
  exact ⟨L, fun n => (hu (Nat.le_mul_of_pos_left n e.succ_pos)).trans
    ((hL n).mono (Submodule.smul_mono_left (Ideal.pow_right_mono hJ n)))⟩

theorem isAdicComplete_maximalIdeal_of_finite (R S : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] [CommRing S] [IsLocalRing S]
    [Algebra R S] [Module.Finite R S] : IsAdicComplete (maximalIdeal S) S := by
  have := IsNoetherianRing.of_finite R S
  have := ReciprocityTheory.ChartRestriction.G.T0.FiniteAlgebraLocalCompletion.isAdicComplete_finite_algebra (R := R) S
  obtain ⟨e, he⟩ : ∃ e, maximalIdeal S ^ e ≤ (maximalIdeal R).map (algebraMap R S) := by
    refine Ideal.exists_pow_le_of_le_radical_of_fg (fun b hb => ?_) (IsNoetherian.noetherian _)
    obtain ⟨N, -, hN⟩ := ReciprocityTheory.ChartRestriction.G.T0.FiniteAlgebraLocalCompletion.exists_pow_mem_map_maximalIdeal (R := R) S b
      fun n hn => eq_maximalIdeal hn ▸ hb
    exact ⟨N, hN⟩
  have := isPrecomplete_of_pow_le
    (ReciprocityTheory.ChartRestriction.G.T0.FiniteAlgebraLocalCompletion.map_maximalIdeal_le_maximal (R := R) S _ inferInstance) he
  exact ⟨⟩

end Nakayama

section IntegralClosure

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (maximalIdeal R) R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  (L : Type*) [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]

include K

theorem finite_integralClosure : Module.Finite R (integralClosure R L) := by
  have := ReciprocityTheory.ChartRestriction.G.T0.FiniteAlgebraLocalCompletion.cl_faithful R K L
  have hinj := FaithfulSMul.algebraMap_injective R L
  set B := integralClosure R L
  have hBn : IsNoetherianRing B := (krullAkizuki K B).1
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm : (maximalIdeal R).map (algebraMap R B) = Ideal.span {algebraMap R B π} := by
    rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have : IsHausdorff ((maximalIdeal R).map (algebraMap R B)) B := by
    refine IsHausdorff.of_isDomain _ ?_
    obtain ⟨n, hn⟩ := Ideal.exists_maximal B
    refine ne_top_of_le_ne_top hn.ne_top (Ideal.map_le_iff_le_comap.2 ?_)
    exact (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal n)).ge
  have halg : Algebra.IsAlgebraic R L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := K) (C := L)).mpr inferInstance
  obtain ⟨s, hsT, hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := K) (B : Set L)).mp
    (IsNoetherian.noetherian _)
  let C := Algebra.adjoin R (s : Set L)
  have hCB : C ≤ B := Algebra.adjoin_le hsT
  have hCf : Module.Finite R C :=
    Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet fun x hx => hsT hx
  have hCn : IsNoetherianRing C := IsNoetherianRing.of_finite R C
  have hCd : Ring.DimensionLEOne C := Ring.DimensionLEOne.of_isIntegral R C
  letI : Algebra C B := (Subalgebra.inclusion hCB).toAlgebra
  have : IsScalarTower R C B := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul C B := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (Subalgebra.inclusion_injective hCB)
  have hfin : Module.Finite C (B ⧸ Ideal.span {algebraMap C B (algebraMap R C π)}) := by
    refine finite_quotient_span_of_birational (fun x => ?_) fun h => ?_
    · have h1 : (x : L) ∈ Submodule.span K (s : Set L) := hs ▸ Submodule.subset_span x.2
      obtain ⟨d, hd⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors R) K _ _ h1
      refine ⟨algebraMap R C d, fun h => ?_, ⟨_, Algebra.span_le_adjoin R _ hd⟩, Subtype.ext ?_⟩
      · have h3 : algebraMap R L d = 0 := congrArg Subtype.val h
        exact nonZeroDivisors.coe_ne_zero d (hinj (h3.trans (map_zero _).symm))
      · change algebraMap R L d * x = (d : R) • (x : L)
        rw [Algebra.smul_def]
    · have h3 : algebraMap R L π = 0 := congrArg Subtype.val h
      exact hπ.ne_zero (hinj (h3.trans (map_zero _).symm))
  have : Module.Finite R (B ⧸ (maximalIdeal R).map (algebraMap R B)) := by
    rw [hm, IsScalarTower.algebraMap_apply R C B]
    exact .trans C _
  exact finite_of_finite_quotient_map (maximalIdeal R)

theorem isDiscreteValuationRing_integralClosure : IsDiscreteValuationRing (integralClosure R L) :=
  have := finite_integralClosure R K L
  ReciprocityTheory.ChartRestriction.G.T0.FiniteAlgebraLocalCompletion.cl_dvr R K L

end IntegralClosure

end GlobalTheory.FormalIsogeny

#print axioms GlobalTheory.FormalIsogeny.finite_integralClosure
#print axioms GlobalTheory.FormalIsogeny.isDiscreteValuationRing_integralClosure
