module

public import NativeInertiaSupportComparison
public import AdicResidueMinpoly
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section


/-! The residue field of the pullback of the canonical local prolongation
is the entire residue field of the local separable closure. -/
noncomputable section

namespace LiftingAudit.ActualPullbackResidueSurjective

open IsDedekindDomain IsLocalRing Polynomial SpectralAdicProlongation
open FunctionFieldRestrictedLocalization ValuationInertiaPullback CompletionCutoutResidue

set_option quotPrecheck false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedSectionVars false

variable {L E : Type*} [Field L] [Field E] (w : ValuationSubring E) (j : L →+* E)

local notation "w₀" => w.comap j

def pullbackIntegerMap : w₀ →+* w :=
  (j.comp (w.comap j).toSubring.subtype).codRestrict w.toSubring (fun z => z.property)

instance : IsLocalHom (pullbackIntegerMap w j) := pullback_isLocalHom w j

def pullbackResidueMap : ResidueField w₀ →+* ResidueField w :=
  ResidueField.map (pullbackIntegerMap w j)

private theorem lift_residue_root [IsSepClosed L] (y : ResidueField w) (n : ℕ)
    (hn : (n : ResidueField w) ≠ 0) (hy : y ^ n = 1) :
    ∃ z, pullbackResidueMap w j z = y := by
  classical
  let r : w₀ →+* ResidueField w := (residue w).comp (pullbackIntegerMap w j)
  let i : w₀ →+* L := ValuationSubring.subtype w₀
  let p : w₀[X] := X ^ n - C 1
  let P : L[X] := p.map i
  have hn' : (n : L) ≠ 0 := by
    intro hz
    have hz' : (n : w₀) = 0 := (ValuationSubring.subtype_injective w₀)
      (by simpa only [map_natCast, map_zero] using hz)
    apply hn
    simpa only [map_natCast, map_zero] using congrArg r hz'
  have hn₀ : n ≠ 0 := by
    intro h
    subst n
    exact hn (Nat.cast_zero)
  have hp : p.Monic := monic_X_pow_sub_C 1 hn₀
  have hP : P.Monic := hp.map _
  have hsep : P.Separable := by
    simpa only [P, p, Polynomial.map_sub, Polynomial.map_pow, map_X, C_1, Polynomial.map_one] using
      (separable_X_pow_sub_C (1 : L) hn' one_ne_zero)
  have hsplit : P.Splits := IsSepClosed.splits_of_separable P hsep
  have hint : Valuation.Integers (ValuationSubring.valuation w₀) w₀ :=
    ⟨ValuationSubring.subtype_injective w₀,
      fun x => (ValuationSubring.valuation_le_one_iff w₀ x.val).mpr x.property,
      fun {_} h => ⟨⟨_, (ValuationSubring.valuation_le_one_iff w₀ _).mp h⟩, rfl⟩⟩
  let liftRoot : {x // x ∈ P.roots} → w₀ := fun x =>
    ⟨x.val, by
      have hx : IsIntegral w₀ x.val := ⟨p, hp, by
        change p.eval₂ i x.val = 0
        rw [← eval_map]
        exact (mem_roots hP.ne_zero).mp x.property⟩
      exact (ValuationSubring.valuation_le_one_iff w₀ x.val).mp
        (hint.isIntegral_iff_v_le_one.mp hx)⟩
  let t : w₀[X] := (P.roots.attach.map fun z => X - C (liftRoot z)).prod
  have htp : t = p := by
    apply Polynomial.map_injective i (ValuationSubring.subtype_injective w₀)
    change (mapRingHom i) (P.roots.attach.map fun z => X - C (liftRoot z)).prod = P
    rw [map_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, coe_mapRingHom, Polynomial.map_sub, map_X, map_C]
    change (P.roots.attach.map fun z => X - C z.val).prod = P
    rw [Multiset.attach_map_val' P.roots (fun z : L => X - C z),
      ← hsplit.eq_prod_roots_of_monic hP]
  have hz : (p.map r).eval y = 0 := by
    simp only [p, Polynomial.map_sub, Polynomial.map_pow, map_X, C_1, Polynomial.map_one,
      eval_sub, eval_pow, eval_X, eval_one, hy, sub_self]
  have hprod : (P.roots.attach.map fun z => y - r (liftRoot z)).prod = 0 := by
    rw [← htp] at hz
    change (evalRingHom y) ((mapRingHom r) (P.roots.attach.map fun z => X - C (liftRoot z)).prod) = 0 at hz
    simpa only [map_multiset_prod, Multiset.map_map, Function.comp_def, coe_mapRingHom,
      Polynomial.map_sub, map_X, map_C, coe_evalRingHom, eval_sub, eval_X, eval_C] using hz
  obtain ⟨z, _, hz'⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
  exact ⟨residue w₀ (liftRoot z), (sub_eq_zero.mp hz').symm⟩

universe u
variable {R : Type u} [CommRing R] [IsDedekindDomain R] (K : Type u) [Field K]
  [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
  [Finite (ResidueField (v.adicCompletionIntegers K))]

local notation "wᵥ" => Valuation.valuationSubring (closureValuation K v)
local notation "ι" => (closureEmbedding K R v).toRingHom
local notation "k" => ResidueField (v.adicCompletionIntegers K)
local notation "κ" => ResidueField wᵥ

theorem actual_pullback_residue_surjective : Function.Surjective (pullbackResidueMap wᵥ ι) := by
  classical
  let : IsSepClosed (SeparableClosure K) := IsSepClosure.sep_closed K
  let : Algebra k κ := (baseResidueMap K v wᵥ (comap_closureValuation K v)).toAlgebra
  let : Algebra.IsAlgebraic k κ := AdicResidueMinpoly.isAlgebraic_residue K v
  intro y
  by_cases hy : y = 0
  · exact ⟨0, (map_zero _).trans hy.symm⟩
  let k' := IntermediateField.adjoin k {y}
  let : FiniteDimensional k k' := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := k) y)
  let : Finite k' := Module.finite_of_finite k
  let : Fintype k' := Fintype.ofFinite k'
  let y' : k' := ⟨y, IntermediateField.mem_adjoin_simple_self k y⟩
  have hy' : y' ≠ 0 := fun he => hy (congrArg Subtype.val he)
  let n := Fintype.card k' - 1
  have hn : (n : k') ≠ 0 := by
    intro h
    have he : n + 1 = Fintype.card k' := Nat.sub_add_cancel Fintype.card_pos
    have he' := congrArg (fun m : ℕ => (m : k')) he
    rw [Nat.cast_add, Nat.cast_one, h, zero_add, FiniteField.cast_card_eq_zero] at he'
    exact one_ne_zero he'
  apply lift_residue_root wᵥ ι y n
  · simpa only [map_natCast, map_zero] using (map_ne_zero k'.val).mpr hn
  · change k'.val y' ^ (Fintype.card k' - 1) = 1
    simpa only [map_pow, map_one] using congrArg k'.val (FiniteField.pow_card_sub_one_eq_one y' hy')

#print axioms actual_pullback_residue_surjective

end LiftingAudit.ActualPullbackResidueSurjective
