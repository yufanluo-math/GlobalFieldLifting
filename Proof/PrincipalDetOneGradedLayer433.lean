module

public import PrincipalAdicMatrixKernel
public import SquareZeroDetSection
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section


/-! The determinant-one depth layers inside the original finite matrix
quotients, with an integral determinant-one lift for each coefficient. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option quotPrecheck false

variable {O ι : Type*} [CommRing O] [Fintype ι] [DecidableEq ι] (π : O)

local notation "R" n:max => PrincipalAdicQuotient π n
local notation "red" h:max => principalAdicReduce π h

theorem principalAdicReduce_comp433 {a b m : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    (red hab).comp (red hbm) = red (hab.trans hbm) := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

private theorem principalDetOne_reduce_twice433 {a b m : ℕ} (hab : a ≤ b) (hbm : b ≤ m)
    (A : GL ι (R m)) :
    GeneralLinearGroup.map (red hab) (GeneralLinearGroup.map (red hbm) A) =
      GeneralLinearGroup.map (red (hab.trans hbm)) A := by
  rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
    principalAdicReduce_comp433]

theorem principalDetOne_graded_coefficient433 [IsDomain O] (hπ : π ≠ 0)
    {a m : ℕ} (ha : 1 ≤ a) (ham : a + 1 ≤ m) (A : GL ι (R m))
    (hdepth : GeneralLinearGroup.map (red ((Nat.le_add_right a 1).trans ham)) A = 1)
    (hdet : GeneralLinearGroup.det A = 1) :
    ∃! X : Matrix ι ι (R 1), X.trace = 0 ∧
      GeneralLinearGroup.map (red ham) A =
        principalMatrixExp π a 1 ha (Multiplicative.ofAdd X) := by
  let B := GeneralLinearGroup.map (red ham) A
  have hB : GeneralLinearGroup.map (red (Nat.le_add_right a 1)) B = 1 := by
    simpa only [B, principalDetOne_reduce_twice433] using hdepth
  obtain ⟨x, hx⟩ := (principalMatrixExp_range π a 1 ha B).mpr hB
  have hdB : GeneralLinearGroup.det B = 1 := by
    simp only [B, GeneralLinearGroup.map_det, hdet, map_one]
  let X := x.toAdd
  have hX : principalMatrixExp π a 1 ha (Multiplicative.ofAdd X) = B := hx
  have ht : X.trace = 0 := (principalMatrixExp_det_iff π a 1 ha hπ X).mp
    ((congrArg GeneralLinearGroup.det hX).trans hdB)
  refine ⟨X, ⟨ht, hX.symm⟩, ?_⟩
  intro Y hY
  exact congrArg Multiplicative.toAdd
    (principalMatrixExp_injective π a 1 ha hπ (hY.2.symm.trans hX.symm))

private theorem principalAdicMk_reflects_units433 [IsLocalRing O]
    (hπ : π ∈ IsLocalRing.maximalIdeal O) {b : ℕ} (hb : 1 ≤ b)
    (x : O) (hx : IsUnit (principalAdicMk π b x)) : IsUnit x := by
  have hI : principalAdicIdeal π ≤ IsLocalRing.maximalIdeal O :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ)
  have hpow : (principalAdicIdeal π) ^ b ≤ principalAdicIdeal π := by
    simpa only [pow_one] using (Ideal.pow_le_pow_right (I := principalAdicIdeal π) hb)
  let f := Ideal.Quotient.factor (hpow.trans hI)
  have hres : IsUnit (IsLocalRing.residue O x) := hx.map f
  exact isUnit_of_map_unit (IsLocalRing.residue O) x hres

theorem principalDetOne_graded_lift433 [IsDomain O] [IsLocalRing O]
    (hπ : π ≠ 0) (hπmax : π ∈ IsLocalRing.maximalIdeal O)
    {a m : ℕ} (ha : 1 ≤ a) (ham : a + 1 ≤ m) (i₀ : ι)
    (X : Matrix ι ι (R 1)) (ht : X.trace = 0) :
    ∃ A : GL ι (R m), GeneralLinearGroup.det A = 1 ∧
      GeneralLinearGroup.map (red ((Nat.le_add_right a 1).trans ham)) A = 1 ∧
      GeneralLinearGroup.map (red ham) A =
        principalMatrixExp π a 1 ha (Multiplicative.ofAdd X) := by
  let B := principalMatrixExp π a 1 ha (Multiplicative.ofAdd X)
  have hdet : GeneralLinearGroup.det B = 1 :=
    (principalMatrixExp_det_iff π a 1 ha hπ X).mpr ht
  obtain ⟨A₀, hA₀, hA₀det⟩ := exists_linear_lift_with_det_of_reflectsUnits
    (principalAdicMk π (a + 1)) Ideal.Quotient.mk_surjective
    (principalAdicMk_reflects_units433 π hπmax (ha.trans (Nat.le_add_right a 1)))
    i₀ B 1 (by rw [map_one, hdet])
  let A := GeneralLinearGroup.map (principalAdicMk π m) A₀
  have hA : GeneralLinearGroup.map (red ham) A = B := hA₀
  refine ⟨A, ?_, ?_, hA⟩
  · simp only [A, GeneralLinearGroup.map_det, hA₀det, map_one]
  · rw [← principalDetOne_reduce_twice433 π (Nat.le_add_right a 1) ham A, hA]
    exact principalMatrixExp_reduces π a 1 ha X

#print axioms principalDetOne_graded_coefficient433
#print axioms principalDetOne_graded_lift433

end LiftingAudit
