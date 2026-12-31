module

public import PrincipalDetOneGradedLayer433

@[expose] public section


/-! Lift and read the original finite determinant-one depth matrices of
arbitrary rank using the same principal ideals and graded maps. -/
noncomputable section

namespace LiftingAudit

open IsLocalRing Matrix

set_option Elab.async false
set_option maxHeartbeats 1450000
set_option quotPrecheck false

variable {O ι : Type*} [CommRing O] [Fintype ι] [DecidableEq ι] (π : O)

local notation "R" n:max => PrincipalAdicQuotient π n
local notation "MG" => GL ι O
local notation "Mat" S:max => Matrix ι ι S

abbrev principalIntegralMatrixLevel433 (d : ℕ) : MG →* GL ι (R d) :=
  GeneralLinearGroup.map (principalAdicMk π d)

local notation "level[" d "]" => principalIntegralMatrixLevel433 (ι := ι) π d
local notation "red[" h "]" => GeneralLinearGroup.map (n := ι) (principalAdicReduce π h)

theorem principalIntegralMatrixLevel_eq_one433 (d : ℕ) (A : MG) :
    level[d] A = 1 ↔ ∀ i j, A.val i j - (1 : Mat O) i j ∈ (principalAdicIdeal π) ^ d := by
  have h : (principalAdicMk π d).mapMatrix (1 : Mat O) = 1 := map_one _
  constructor
  · intro hv i j
    have he : (principalAdicMk π d).mapMatrix A.val = (principalAdicMk π d).mapMatrix (1 : Mat O) :=
      (congrArg Units.val hv).trans h.symm
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change principalAdicMk π d (A.val i j - (1 : Mat O) i j) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg (fun M : Mat (R d) => M i j) he)
  · intro hf
    apply Units.ext
    change (principalAdicMk π d).mapMatrix A.val = (1 : Mat (R d))
    rw [← h]
    apply Matrix.ext
    intro i j
    have he : principalAdicMk π d (A.val i j - (1 : Mat O) i j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hf i j)
    rw [map_sub] at he
    exact sub_eq_zero.mp he

theorem principalIntegralMatrixLevel_pow433 (d : ℕ) (A : MG) (X : Mat O)
    (hA : A.val = 1 + π ^ d • X) : level[d] A = 1 := by
  apply (principalIntegralMatrixLevel_eq_one433 π d A).mpr
  intro i j
  rw [hA, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
  exact (principalAdic_mem_pow_iff π).mpr ⟨X i j, rfl⟩

theorem principalIntegralMatrixLevel_has_coefficient433 (d : ℕ) (A : MG)
    (hA : level[d] A = 1) : ∃ X : Mat O, A.val = 1 + π ^ d • X := by
  have hf := (principalIntegralMatrixLevel_eq_one433 π d A).mp hA
  choose x hx using fun i j => (principalAdic_mem_pow_iff π).mp (hf i j)
  refine ⟨Matrix.of x, Matrix.ext fun i j => ?_⟩
  change A.val i j = (1 : Mat O) i j + π ^ d * x i j
  exact (sub_eq_iff_eq_add.mp (hx i j)).trans (add_comm _ _)

theorem principalIntegralMatrixLevel_exp433 (d : ℕ) (hd : 1 ≤ d) (A : MG) (X : Mat O)
    (hA : A.val = 1 + π ^ d • X) :
    level[d + 1] A = principalMatrixExp π d 1 hd
      (Multiplicative.ofAdd ((principalAdicMk π 1).mapMatrix X)) := by
  apply Units.ext
  change (principalAdicMk π (d + 1)).mapMatrix A.val =
    1 + principalMatrixShift π d 1 ((principalAdicMk π 1).mapMatrix X)
  rw [hA, map_add, map_one]
  apply congrArg (fun W => 1 + W)
  apply Matrix.ext
  intro i j
  change principalAdicMk π (d + 1) ((π ^ d • X) i j) =
    principalAdicShift π d 1 (principalAdicMk π 1 (X i j))
  rw [Matrix.smul_apply, smul_eq_mul, principalAdicShift_mk]

theorem principalIntegralMatrixLevel_reduce433 {a m : ℕ} (ham : a ≤ m) (A : MG) :
    red[ham] (level[m] A) = level[a] A := by
  apply Units.ext
  exact Matrix.ext (fun _ _ => rfl)

theorem principalFiniteDetOne_integral_lift433 [IsLocalRing O]
    (hπ : π ∈ maximalIdeal O) {m : ℕ} (hm : 1 ≤ m) (i₀ : ι) (A : GL ι (R m))
    (hA : GeneralLinearGroup.det A = 1) : ∃ B : MG, level[m] B = A ∧ GeneralLinearGroup.det B = 1 := by
  have reflect (x : O) (hx : IsUnit (principalAdicMk π m x)) : IsUnit x := by
    have hI : principalAdicIdeal π ≤ maximalIdeal O :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ)
    have hp : (principalAdicIdeal π) ^ m ≤ principalAdicIdeal π := by
      simpa only [pow_one] using (Ideal.pow_le_pow_right (I := principalAdicIdeal π) hm)
    let f := Ideal.Quotient.factor (hp.trans hI)
    have hx' : IsUnit (residue O x) := hx.map f
    exact isUnit_of_map_unit (residue O) x hx'
  exact exists_linear_lift_with_det_of_reflectsUnits
    (principalAdicMk π m) Ideal.Quotient.mk_surjective reflect i₀ A 1 (by rw [map_one, hA])

#print axioms principalIntegralMatrixLevel_eq_one433
#print axioms principalIntegralMatrixLevel_pow433
#print axioms principalIntegralMatrixLevel_has_coefficient433
#print axioms principalIntegralMatrixLevel_exp433
#print axioms principalIntegralMatrixLevel_reduce433
#print axioms principalFiniteDetOne_integral_lift433

end LiftingAudit
