module

public import TheSameStationaryLocalPlanMarksTheActualConjugateSeed433
public import ActualStationaryTameFamilies

@[expose] public section


noncomputable section

namespace LiftingAudit

open IsLocalRing Matrix GroundTheory.ProfCoh
open ActualStationaryTameFamilies ActualTraceZeroCoefficients

set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3500000

variable {O I H : Type} [CommRing O] [IsLocalRing O] [Fintype I] [DecidableEq I] [Group H]
  (π : O)

local notation "lev" j:arg => principalIntegralMatrixLevel433 (ι := I) π j
local notation "T" => principalTraceZero I O

/-- The literal integral anti-invariant cochains for the given complex
conjugation. Evaluation on the identity is zero. -/
def integralRealInvolutionLattice433 (c : H) (center : H →* GL I O) :
    Submodule O (H → T) where
  carrier := {z | z 1 = 0 ∧ traceZeroConjugation (center c) (z c) = -z c}
  zero_mem' := ⟨rfl, by simp⟩
  add_mem' {x y} hx hy := by
    refine ⟨by simp only [Pi.add_apply, hx.1, hy.1, add_zero], ?_⟩
    change traceZeroConjugation (center c) (x c + y c) = -(x c + y c)
    rw [map_add, hx.2, hy.2, neg_add]
  smul_mem' a z hz := by
    refine ⟨by simp only [Pi.smul_apply, hz.1, smul_zero], ?_⟩
    let e := reframeIntegralLocalCochains433 (H := H) (center c)
    change e (a • z) c = -(a • z c)
    rw [map_smul]
    change a • traceZeroConjugation (center c) (z c) = -(a • z c)
    rw [hz.2, smul_neg]

omit [IsLocalRing O] in
private theorem redTraceZeroRealConjugation433 (j : ℕ) (P : GL I O) (z : T) :
    traceZeroMap (principalAdicMk π j) (traceZeroConjugation P z) =
      traceZeroConjugation ((lev j) P) (traceZeroMap (principalAdicMk π j) z) := by
  apply Subtype.ext
  change (principalAdicMk π j).mapMatrix (P.val * z.val * (P⁻¹).val) = _
  rw [map_mul, map_mul]
  rfl

private theorem realDividedConjugationReadsTheLiteralWindow433
    (hπ : π ∈ maximalIdeal O) (X : GL I O) (z : T)
    (anti : traceZeroConjugation X z = -z)
    (t a j : ℕ) (bound : j + t ≤ a) (positive : 0 < a - t) (fit : j ≤ a)
    (q : O) (two : (2 : O) * q = π ^ t) :
    ∃ P : GL I O, (lev (a - t)) P = 1 ∧
      (lev (a + j)) (P * X * P⁻¹) =
        principalTraceZeroExp π a j fit
          (Multiplicative.ofAdd (traceZeroMap (principalAdicMk π j) z)) * (lev (a + j)) X := by
  let B := (-q) • z.val
  have Bunit : IsUnit ((1 : Matrix I I O) - π ^ (a - t) • B) := by
    simpa only [neg_one_mul, neg_smul, sub_eq_add_neg] using
      near_identity_unit π hπ positive (-1) B
  let P : GL I O := Bunit.unit
  have form : P.val = 1 - π ^ (a - t) • B := Bunit.unit_spec
  have near : (lev (a - t)) P = 1 :=
    principalIntegralMatrixLevel_pow433 π _ P (-B) (by rw [form, smul_neg, sub_eq_add_neg])
  have antiMatrix : X.val * z.val * (X⁻¹).val = -z.val := congrArg Subtype.val anti
  have cross : X.val * z.val = -(z.val * X.val) := by
    calc
      _ = X.val * z.val * (X⁻¹).val * X.val := by
        rw [mul_assoc (X.val * z.val), show (X⁻¹).val * X.val = 1 from Units.inv_mul X, mul_one]
      _ = _ := by rw [antiMatrix, neg_mul]
  have divided : X.val * B - B * X.val = π ^ t • (z.val * X.val) := by
    dsimp only [B]
    rw [Matrix.mul_smul, Matrix.smul_mul, cross, smul_neg, neg_smul,
      neg_neg, sub_neg_eq_add, ← add_smul, ← two_mul, two]
  have estimate := relative_conjugation π bound P.val (P⁻¹).val X.val (X⁻¹).val B z.val
    form (Units.mul_inv P) (Units.mul_inv X) divided
  have idealRead : PowerIdeal O π (a + j) ≤ (principalAdicIdeal π) ^ (a + j) := by
    rw [principalAdicIdeal, Ideal.span_singleton_pow]
  have actual := congrArg (Ideal.Quotient.factor idealRead).mapMatrix estimate
  have calcRed : (principalAdicMk π (a + j)).mapMatrix (P * X * P⁻¹ * X⁻¹).val =
      (principalAdicMk π (a + j)).mapMatrix (1 + π ^ a • z.val) := by
    exact actual
  refine ⟨P, near, ?_⟩
  apply mul_inv_eq_iff_eq_mul.mp
  rw [← map_inv (lev (a + j)), ← map_mul]
  apply Units.ext
  change (principalAdicMk π (a + j)).mapMatrix (P * X * P⁻¹ * X⁻¹).val =
    1 + principalMatrixShift π a j ((principalAdicMk π j).mapMatrix z.val)
  rw [calcRed, map_add, map_one]
  apply congrArg (fun W => 1 + W)
  apply Matrix.ext
  intro i k
  change principalAdicMk π (a + j) ((π ^ a • z.val) i k) =
    principalAdicShift π a j (principalAdicMk π j (z.val i k))
  rw [Matrix.smul_apply, smul_eq_mul, principalAdicShift_mk]

variable [TopologicalSpace H] [DiscreteTopology H] [TopologicalSpace O]

/-- Every member of the actual real-place family is an integral conjugate
of the prescribed lift through depth `R`. Its determinant is unchanged,
and all original integral anti-invariant directions are realized through
every width `j ≤ R` with the manuscript bound `R+t`. -/
theorem theOriginalRealInvolution_hasItsFixedDeterminantStationaryFamily433
    (hπ : π ∈ maximalIdeal O) (c : H) (all : ∀ g : H, g = 1 ∨ g = c)
    (center : H →* GL I O) (R t : ℕ) (positive : 0 < R)
    (q : O) (two : (2 : O) * q = π ^ t) :
    let Z := integralRealInvolutionLattice433 c center
    let family := {σ : H →* GL I O | ∃ U : GL I O, (lev R) U = 1 ∧
      σ = reframeIntegralLocalRepresentation433 U center}
    center ∈ family ∧
      (∀ σ ∈ family, Continuous σ ∧ GeneralLinearGroup.det.comp σ = GeneralLinearGroup.det.comp center) ∧
      (∀ σ ∈ family, ∀ g, (lev R) (σ g) = (lev R) (center g)) ∧
      ∀ j ≤ R, ∀ a, R + t ≤ a → ∀ fit : j ≤ a,
        bufferedIntegralRealizes433 π family a j fit (reducedLocalMatrixLattice433 π Z j : Set _) := by
  dsimp only
  refine ⟨⟨1, map_one _, MonoidHom.ext fun g => by simp [reframeIntegralLocalRepresentation433]⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨U, _, rfl⟩
    refine ⟨continuous_of_discreteTopology, MonoidHom.ext fun g => ?_⟩
    change GeneralLinearGroup.det (U * center g * U⁻¹) = GeneralLinearGroup.det (center g)
    rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det U), mul_assoc, mul_inv_cancel, mul_one]
  · rintro _ ⟨U, hU, rfl⟩ g
    rw [reframeIntegralLocalMatrixLevel433, hU, one_mul, inv_one, mul_one]
  · rintro j jR a depth fit _ ⟨U, hU, rfl⟩ z hz
    obtain ⟨v, reads⟩ := hz
    let σ := reframeIntegralLocalRepresentation433 U center
    let zᵤ := traceZeroConjugation U (v.val c)
    have anti : traceZeroConjugation (σ c) zᵤ = -zᵤ := by
      let act := (traceZeroRep (MonoidHom.id (GL I O))).ρ
      have actions : act (σ c * U) = act (U * center c) := by
        congr 1
        change U * center c * U⁻¹ * U = _
        rw [mul_assoc (U * center c), inv_mul_cancel, mul_one]
      rw [map_mul, map_mul] at actions
      have same : traceZeroConjugation (σ c) zᵤ =
          traceZeroConjugation U (traceZeroConjugation (center c) (v.val c)) :=
        DFunLike.congr_fun actions (v.val c)
      exact same.trans (by rw [v.property.2, map_neg])
    obtain ⟨P, near, varies⟩ := realDividedConjugationReadsTheLiteralWindow433 π hπ (σ c) zᵤ anti
      t a j (by omega) (by omega) fit q two
    have Pnear : (lev R) P = 1 := by
      rw [← principalIntegralMatrixLevel_reduce433 π (by omega : R ≤ a - t) P, near, map_one]
    let τ := reframeIntegralLocalRepresentation433 P σ
    refine ⟨τ, ⟨P * U, by rw [map_mul, Pnear, hU, mul_one], MonoidHom.ext fun g => ?_⟩, ?_⟩
    · change P * (U * center g * U⁻¹) * P⁻¹ = P * U * center g * (P * U)⁻¹
      simp only [_root_.mul_inv_rev, mul_assoc]
    · intro g
      rcases all g with hg | hg
      · subst g
        have zero : z 1 = 0 := by
          rw [← congrFun reads 1]
          change traceZeroMap (principalAdicMk π j) (v.val 1) = 0
          rw [v.property.1, map_zero]
        simp only [zero, show Multiplicative.ofAdd (0 : principalTraceZero I _) = 1 from rfl,
          map_one, one_mul]
      · subst g
        have Ulow : (lev j) U = 1 := by
          rw [← principalIntegralMatrixLevel_reduce433 π jR U, hU, map_one]
        have zread : traceZeroMap (principalAdicMk π j) zᵤ = z c := by
          rw [← congrFun reads c]
          change traceZeroMap (principalAdicMk π j) (traceZeroConjugation U (v.val c)) = _
          rw [redTraceZeroRealConjugation433, Ulow]
          apply Subtype.ext
          change (1 : Matrix I I _) * _ * 1 = _
          rw [one_mul, mul_one]
          rfl
        rw [zread] at varies
        exact varies.symm

#print axioms integralRealInvolutionLattice433
#print axioms theOriginalRealInvolution_hasItsFixedDeterminantStationaryFamily433

end LiftingAudit
