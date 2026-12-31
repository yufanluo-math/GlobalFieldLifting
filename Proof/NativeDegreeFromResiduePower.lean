module

public import GroundTheory.LocalFields.MaximalUnramified

@[expose] public section


/-! A power action on the residue field of any prolongation detects
the native arithmetic unramified degree via the same prime-to-residue
characteristic roots of unity. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.LocalField GroundTheory.LocalField.Abstract
  GroundTheory.LocalField.Abstract.ProfiniteInteger ValuativeRel Polynomial

set_option maxSynthPendingDepth 1
set_option maxHeartbeats 650000

private theorem residue_injective_on_roots {W : Type} [CommRing W] [IsLocalRing W]
    {m : ℕ} (hm : (m : IsLocalRing.ResidueField W) ≠ 0) {x y : W}
    (hx : x ^ m = 1) (hy : y ^ m = 1)
    (hxy : IsLocalRing.residue W x = IsLocalRing.residue W y) : x = y := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ Nat.cast_zero)
  have hxu : IsUnit x := (isUnit_pow_iff hm0).mp (hx ▸ isUnit_one)
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := X ^ m - C 1)
    (by simp [hx]) (by simp [hy]) ?_ ?_
  · rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff,
      map_sub, hxy, sub_self]
  · simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul,
      eval_pow, eval_X]
    refine IsUnit.mul ?_ (hxu.pow _)
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    simpa using hm

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [HasUnramifiedRoots K Ω]

/-- A residue power in a valuation model with the actual finite base
residue field is the corresponding native degree. In particular the
exponents `1` and `0` detect arithmetic Frobenius and inertia. -/
theorem nativeDegree_of_residuePower
    (W : ValuationSubring Ω) (ι : 𝓀[K] →+* IsLocalRing.ResidueField W)
    (φ : Gal(Ω/K)) (φW : W →+* W) (hφ : ∀ x : W, ((φW x : W) : Ω) = φ (x : Ω))
    (a : ℕ) (ha : ∀ x : W, IsLocalRing.residue W (φW x) = (IsLocalRing.residue W x) ^ Nat.card 𝓀[K] ^ a) :
    unramifiedDegree K Ω φ = Multiplicative.ofAdd (a : ProfiniteInteger) := by
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  funext j
  change unramifiedCoord K φ j = proj j (a : ProfiniteInteger)
  rw [map_natCast]
  symm
  apply (natCast_eq_unramifiedCoord_iff_forall φ j a).mpr
  intro ζ hζ
  let m := Nat.card 𝓀[K] ^ (j : ℕ) - 1
  let q := Nat.card 𝓀[K]
  have hmK : (m : 𝓀[K]) ≠ 0 := natCast_card_pow_sub_one_ne_zero (K := K) j.ne_zero
  have hmW : (m : IsLocalRing.ResidueField W) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero ι).2 hmK
  have hm0 : m ≠ 0 := fun h => hmK (h ▸ Nat.cast_zero)
  have hv : W.valuation ζ ^ m = 1 := by rw [← map_pow, hζ, map_one]
  have hζW : ζ ∈ W := by
    rw [← ValuationSubring.valuationSubring_valuation W, Valuation.mem_valuationSubring_iff]
    exact le_of_not_gt fun h => (hv ▸ one_lt_pow₀ h hm0).false
  let z : W := ⟨ζ, hζW⟩
  have hz : z ^ m = 1 := Subtype.ext hζ
  have hφz : φW z ^ m = 1 := by rw [← map_pow, hz, map_one]
  have hpow : (z ^ q ^ a) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have hr : IsLocalRing.residue W (φW z) = IsLocalRing.residue W (z ^ q ^ a) := by
    rw [map_pow]
    exact ha z
  have he := residue_injective_on_roots hmW hφz hpow hr
  exact (hφ z).symm.trans (congrArg Subtype.val he)

/-- Over an algebraic residue extension, the native degree determines
the action on the residue field of the chosen prolongation. -/
theorem residuePower_of_nativeDegree
    (W : ValuationSubring Ω) (ι : 𝓀[K] →+* IsLocalRing.ResidueField W)
    (hAlg : letI := ι.toAlgebra; Algebra.IsAlgebraic 𝓀[K] (IsLocalRing.ResidueField W))
    (φ : Gal(Ω/K)) (φW : W ≃+* W) (hφ : ∀ x : W, ((φW x : W) : Ω) = φ (x : Ω))
    (a : ℕ) (ha : unramifiedDegree K Ω φ = Multiplicative.ofAdd (a : ProfiniteInteger)) :
    ∀ y : IsLocalRing.ResidueField W,
      IsLocalRing.ResidueField.mapEquiv φW y = y ^ Nat.card 𝓀[K] ^ a := by
  let k := 𝓀[K]
  let κ := IsLocalRing.ResidueField W
  let : Algebra k κ := ι.toAlgebra
  intro y
  by_cases hy : y = 0
  · rw [hy, map_zero, zero_pow (pow_ne_zero _ Nat.card_pos.ne')]
  let E := IntermediateField.adjoin k {y}
  let : FiniteDimensional k E :=
    IntermediateField.adjoin.finiteDimensional ((hAlg.isAlgebraic y).isIntegral)
  let n := Module.finrank k E
  have hn : n ≠ 0 := (Module.finrank_pos (R := k) (M := E)).ne'
  have hcard : Nat.card E = Nat.card k ^ n := Module.natCard_eq_pow_finrank
  let : Finite E := Nat.finite_of_card_ne_zero (hcard.trans_ne (pow_ne_zero _ Nat.card_pos.ne'))
  let : Fintype E := Fintype.ofFinite E
  let m := Nat.card k ^ n - 1
  let yE : E := ⟨y, IntermediateField.subset_adjoin k _ (Set.mem_singleton _)⟩
  have hyE : yE ≠ 0 := fun h => hy (congrArg Subtype.val h)
  have hyPow : y ^ m = 1 := by
    have he : yE ^ m = 1 := by
      rw [show m = Fintype.card E - 1 by rw [← Nat.card_eq_fintype_card, hcard]]
      exact FiniteField.pow_card_sub_one_eq_one yE hyE
    exact congrArg Subtype.val he
  have hmK : (m : k) ≠ 0 := natCast_card_pow_sub_one_ne_zero (K := K) hn
  have hmW : (m : κ) ≠ 0 := by
    rw [← map_natCast ι]
    exact (map_ne_zero ι).2 hmK
  have hm0 : m ≠ 0 := fun h => hmK (h ▸ Nat.cast_zero)
  let : NeZero m := ⟨hm0⟩
  obtain ⟨ζ, hζ⟩ := HasUnramifiedRoots.exists_isPrimitiveRoot (K := K) (Ω := Ω) n hn
  have hv : W.valuation ζ ^ m = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  have hζW : ζ ∈ W := by
    rw [← ValuationSubring.valuationSubring_valuation W, Valuation.mem_valuationSubring_iff]
    exact le_of_not_gt fun h => (hv ▸ one_lt_pow₀ h hm0).false
  let z : W := ⟨ζ, hζW⟩
  have hz : z ^ m = 1 := Subtype.ext hζ.pow_eq_one
  have hzPow (j : ℕ) : (z ^ j) ^ m = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  have hprimitive : IsPrimitiveRoot (IsLocalRing.residue W z) m := by
    refine ⟨by rw [← map_pow, hz, map_one], fun j hj => hζ.dvd_of_pow_eq_one j ?_⟩
    have heq : z ^ j = 1 := residue_injective_on_roots hmW (hzPow j) (one_pow _)
      (by rw [map_pow, map_one, hj])
    exact congrArg Subtype.val heq
  obtain ⟨j, _, hrep⟩ := hprimitive.eq_pow_of_pow_eq_one hyPow
  have hNative := (unramifiedDegree_eq_ofAdd_natCast_iff φ a).mp ha
  have hfix : φW (z ^ j) = (z ^ j) ^ Nat.card k ^ a := by
    apply Subtype.ext
    rw [hφ]
    exact hNative _ ⟨n, hn, congrArg Subtype.val (hzPow j)⟩
  rw [← hrep, ← map_pow]
  change IsLocalRing.residue W (φW (z ^ j)) = (IsLocalRing.residue W (z ^ j)) ^ _
  rw [hfix, map_pow]

#print axioms nativeDegree_of_residuePower
#print axioms residuePower_of_nativeDegree

end LiftingAudit
