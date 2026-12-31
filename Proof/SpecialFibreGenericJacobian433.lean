module

public import AugmentedFormalJacobianHeight433
public import PrimeQuotientGenericLocalization433
public import ChooseFormalJacobianMinor433

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries RingTheory.Sequence

set_option maxHeartbeats 4100000

/-- Evaluate the true formal Jacobian in the fraction field of the prime
quotient, the field over which the generic rank is measured. -/
def formalJacobianMatrixAtPrime433 {k σ : Type} [Field k] {r : ℕ}
    (F : Fin r → MvPowerSeries σ k) (P : Ideal (MvPowerSeries σ k)) [P.IsPrime] :
    Matrix (Fin r) σ (FractionRing (MvPowerSeries σ k ⧸ P)) :=
  Matrix.of fun j i => algebraMap (MvPowerSeries σ k ⧸ P)
    (FractionRing (MvPowerSeries σ k ⧸ P)) (Ideal.Quotient.mk P (pderiv (R := k) i (F j)))

/-- The implication used from Hauser–Woblistin, Proposition 2.5, restricted
to its formal case and to the generic point of a prime ideal. The explicit
regularity premise refers to the localization of the quotient at that point. -/
def FormalGenericJacobianCriterion433 (k : Type) [Field k] : Prop :=
  ∀ [PerfectField k] (σ : Type) [Fintype σ] (r : ℕ)
    (G : Fin r → MvPowerSeries (Option σ) k)
    (P : Ideal (MvPowerSeries (Option σ) k)) [P.IsPrime],
    Ideal.span (Set.range G) = P →
    let Q := P.map (Ideal.Quotient.mk P)
    ∀ [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q) →
      ((formalJacobianMatrixAtPrime433 G P).rank : ℕ∞) =
        (P.map (algebraMap _ (Localization.AtPrime P))).height

/-- A prime regular presentation of the special fibre over a finite field
has a nonzero actual formal Jacobian minor, using the stated external
formal Jacobian criterion. The theorem verifies all its generic-point
hypotheses, converts its rank to row independence, selects the minor and
descends it from the augmented power series ring. -/
theorem exists_special_fibre_formal_jacobian_minor433
    {k σ : Type} [Field k] [Finite k] [Fintype σ] {r : ℕ}
    (F : Fin r → MvPowerSeries σ k) [(Ideal.span (Set.range F)).IsPrime]
    (hreg : IsRegular (MvPowerSeries σ k) (List.ofFn F))
    (hw : FormalGenericJacobianCriterion433 k) :
    ∃ columns : Fin r ↪ σ,
      LiftingCharZero.FormalArc.selectedJacobianMinor columns F ∉ Ideal.span (Set.range F) := by
  classical
  let P : Ideal (MvPowerSeries σ k) := Ideal.span (Set.range F)
  let A := MvPowerSeries (Option σ) k
  let P' : Ideal A := P.map unchangedFormalEquation433
  let G (j : Fin r) : A := unchangedFormalEquation433 (F j)
  obtain ⟨hP', _, hheight⟩ := augmented_formal_jacobian_generic_hypotheses F hreg
  let : P'.IsPrime := hP'
  have hG : Ideal.span (Set.range G) = P' := by
    change Ideal.span (Set.range G) = (Ideal.span (Set.range F)).map unchangedFormalEquation433
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨hQ, _, hregular⟩ := prime_quotient_generic_localization_regular P'
  let : (P'.map (Ideal.Quotient.mk P')).IsPrime := hQ
  let M := formalJacobianMatrixAtPrime433 G P'
  have hrank : M.rank = r := by
    have h := (hw σ r G P' hG hregular).trans hheight
    exact_mod_cast h
  have hrows : LinearIndependent (FractionRing (A ⧸ P')) M.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    rw [Set.finrank, ← Matrix.rank_eq_finrank_span_row, hrank, Fintype.card_fin]
  obtain ⟨c, hc⟩ := LiftingCharZero.FormalArc.exists_selectedJacobianMinor_not_mem_of_generic_row_rank G P' hrows
  exact original_jacobian_minor_of_dummy_variable_minor P F c hc

#print axioms formalJacobianMatrixAtPrime433
#print axioms exists_special_fibre_formal_jacobian_minor433

end LiftingCharZero.PadicFixedDeterminant
