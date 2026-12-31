module

public import TheOriginalRealInvolutionHasItsFixedDeterminantStationaryFamily433

@[expose] public section


noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh Matrix

set_option Elab.async false

/-- The exact lattice used to realize the real windows is saturated and
gives continuous cocycles containing every original coboundary. -/
theorem theOriginalRealInvolutionLattice_hasItsIntegralCochainConditions433
    {O I H : Type} [CommRing O] [IsDomain O] [Fintype I] [DecidableEq I]
    [Group H] [TopologicalSpace H] [DiscreteTopology H] [TopologicalSpace O]
    (c : H) (square : c * c = 1) (all : ∀ g : H, g = 1 ∨ g = c)
    (center : H →* GL I O) :
    let T := principalTraceZero I O
    let Z := integralRealInvolutionLattice433 c center
    (∀ z ∈ Z, Continuous z) ∧
    (∀ (a : O), a ≠ 0 → ∀ z : H → T, a • z ∈ Z ↔ z ∈ Z) ∧
    (∀ y, (fun g => (traceZeroRep center).ρ g y - y) ∈ Z) ∧
    ∀ z ∈ Z, ∀ g t, (traceZeroRep center).ρ g (z t) - z (g * t) + z g = 0 := by
  let T := principalTraceZero I O
  let Z := integralRealInvolutionLattice433 c center
  let J := (traceZeroRep center).ρ
  have sq (y : T) : J c (J c y) = y := by
    have h := J.map_mul c c
    rw [square, map_one] at h
    exact (DFunLike.congr_fun h y).symm
  have cancel (a : O) (ha : a ≠ 0) (x y : T) (same : a • x = a • y) : x = y := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact mul_left_cancel₀ ha (congrArg (fun u : T => u.val i j) same)
  refine ⟨fun _ _ => continuous_of_discreteTopology, ?_, ?_, ?_⟩
  · intro a ha z
    constructor
    · intro hz
      change (a • z) 1 = 0 ∧ traceZeroConjugation (center c) ((a • z) c) = -((a • z) c) at hz
      have first : a • z 1 = a • (0 : T) := hz.1.trans (smul_zero a).symm
      have second := hz.2
      let e := reframeIntegralLocalCochains433 (H := H) (center c)
      change e (a • z) c = -(a • z c) at second
      rw [map_smul] at second
      change a • traceZeroConjugation (center c) (z c) = -(a • z c) at second
      exact ⟨cancel a ha _ _ first, cancel a ha _ _ (second.trans (smul_neg a (z c)).symm)⟩
    · exact Z.smul_mem a
  · intro y
    change J 1 y - y = 0 ∧ J c (J c y - y) = -(J c y - y)
    constructor
    · rw [map_one]
      exact sub_self y
    · rw [map_sub, sq, neg_sub]
  · intro z hz g t
    change z 1 = 0 ∧ J c (z c) = -z c at hz
    change J g (z t) - z (g * t) + z g = 0
    rcases all g with hg | hg <;> rcases all t with ht | ht
    · rw [hg, ht, one_mul, hz.1, map_zero, sub_zero, add_zero]
    · rw [hg, ht, one_mul, map_one, hz.1, add_zero]
      exact sub_self (z c)
    · rw [hg, ht, mul_one, hz.1, map_zero, zero_sub, neg_add_cancel]
    · rw [hg, ht, square, hz.1, hz.2, sub_zero, neg_add_cancel]

#print axioms theOriginalRealInvolutionLattice_hasItsIntegralCochainConditions433

end LiftingAudit
