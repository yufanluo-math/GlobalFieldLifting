module

public import FormalFrobeniusBlocks433
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section


/-! Derivations of the original multivariate formal power series ring over a
perfect field of prime characteristic. The Frobenius block expansion makes
continuity unnecessary. -/

open scoped BigOperators

noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

variable {k σ M : Type*} [Field k] [Fintype σ] [DecidableEq σ]
  [AddCommGroup M] [Module k M] [Module (MvPowerSeries σ k) M]

/-- A derivation vanishes if it vanishes on every formal variable. -/
theorem formalDerivation_eq_zero_of_X433 {p : ℕ} [CharP k p] [ExpChar k p]
    [PerfectRing k p] (hp : p ≠ 0) (D : Derivation k (MvPowerSeries σ k) M)
    (hD : ∀ i, D (X i) = 0) : D = 0 := by
  have hpow (f : MvPowerSeries σ k) : D (f ^ p) = 0 := by
    rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
  have hprod (s : Finset σ) (n : σ → ℕ) :
      D (∏ i ∈ s, (X i : MvPowerSeries σ k) ^ n i) = 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp [Finset.prod_insert hi, D.leibniz, D.leibniz_pow, hD, ih]
  have hmonomial (e : σ →₀ ℕ) : D (monomial e 1) = 0 := by
    rw [MvPowerSeries.monomial_one_eq, Finsupp.prod]
    exact hprod e.support e
  apply Derivation.ext
  intro f
  change D f = 0
  conv_lhs => rw [← formalFrobeniusBlock_sum433 hp f]
  rw [map_sum]
  simp [D.leibniz, hpow, hmonomial]

variable [IsScalarTower k (MvPowerSeries σ k) M]

/-- The derivation with prescribed values on the variables. Its value on a
series is the sum of the actual formal partial derivatives times those values. -/
def formalDerivationOfVariables433 (v : σ → M) : Derivation k (MvPowerSeries σ k) M :=
  ∑ i, (LinearMap.toSpanSingleton (MvPowerSeries σ k) M (v i)).compDer (pderiv (R := k) i)

omit [DecidableEq σ] in
theorem formalDerivationOfVariables433_apply (v : σ → M) (f : MvPowerSeries σ k) :
    formalDerivationOfVariables433 v f = ∑ i, pderiv (R := k) i f • v i := by
  change (Derivation.coeFnAddMonoidHom (∑ i,
    (LinearMap.toSpanSingleton (MvPowerSeries σ k) M (v i)).compDer (pderiv (R := k) i))) f = _
  simp only [map_sum, Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply,
    Derivation.coe_comp, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    Derivation.coeFn_coe, LinearMap.toSpanSingleton_apply]

omit [DecidableEq σ] in
@[simp] theorem formalDerivationOfVariables433_X (v : σ → M) (j : σ) :
    formalDerivationOfVariables433 v (X (R := k) j) = v j := by
  rw [formalDerivationOfVariables433_apply, Finset.sum_eq_single j]
  · rw [pderiv_X_self, one_smul]
  · intro i _ hij
    rw [pderiv_X_of_ne (R := k) (Ne.symm hij), zero_smul]
  · simp

/-- Every derivation on the formal series ring is given by the actual formal
partial derivatives, with coefficients its values on the formal variables. -/
theorem formalDerivationOfVariables433_eq {p : ℕ} [CharP k p] [ExpChar k p]
    [PerfectRing k p] (hp : p ≠ 0) (D : Derivation k (MvPowerSeries σ k) M) :
    formalDerivationOfVariables433 (fun i => D (X i)) = D := by
  apply sub_eq_zero.mp
  apply formalDerivation_eq_zero_of_X433 hp
  intro i
  simp

#print axioms formalDerivation_eq_zero_of_X433
#print axioms formalDerivationOfVariables433_apply
#print axioms formalDerivationOfVariables433_X
#print axioms formalDerivationOfVariables433_eq

end LiftingCharZero.PadicFixedDeterminant
