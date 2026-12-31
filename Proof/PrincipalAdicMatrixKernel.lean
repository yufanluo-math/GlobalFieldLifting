module

public import PrincipalAdicDepthShift
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

@[expose] public section


/-! The matrix congruence kernel, its determinant, and its actual conjugation
action at a square-zero principal adic layer. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R : Type*} [CommRing R] (π : R) {ι : Type*} (m t : ℕ)

local notation "B" => PrincipalAdicQuotient π t
local notation "C" => PrincipalAdicQuotient π (m + t)
local notation "r" => (principalAdicReduce π (Nat.le_add_left t m))
local notation "p" => (principalAdicReduce π (Nat.le_add_right m t))
local notation "Δ" => principalAdicShift π m t

def principalMatrixShift (X : Matrix ι ι B) : Matrix ι ι C := X.map Δ

local notation "D" => principalMatrixShift π m t

@[simp]
theorem principalMatrixShift_add (X Y : Matrix ι ι B) : D (X + Y) = D X + D Y :=
  Matrix.ext fun i j => map_add Δ (X i j) (Y i j)

@[simp]
theorem principalMatrixShift_zero : D (0 : Matrix ι ι B) = 0 :=
  Matrix.ext fun _ _ => map_zero Δ

variable [Fintype ι]

theorem principalMatrixShift_trace (X : Matrix ι ι B) : (D X).trace = Δ X.trace := by
  exact (map_sum Δ (fun i => X i i) Finset.univ).symm

theorem principalMatrixShift_mul_zero (ht : t ≤ m) (X Y : Matrix ι ι B) : D X * D Y = 0 := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, principalMatrixShift, Matrix.map_apply, principalAdicShift_mul_zero π ht,
    Finset.sum_const_zero, Matrix.zero_apply]

variable [DecidableEq ι]

theorem principalMatrixShift_commute_left (A : Matrix ι ι C) (X : Matrix ι ι B) :
    A * D X = D ((r).mapMatrix A * X) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, principalMatrixShift, Matrix.map_apply, principalAdicShift_mul π m t,
    RingHom.mapMatrix_apply, map_sum]

theorem principalMatrixShift_commute_right (A : Matrix ι ι C) (X : Matrix ι ι B) :
    D X * A = D (X * (r).mapMatrix A) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, principalMatrixShift, Matrix.map_apply, RingHom.mapMatrix_apply, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (Δ (X i k)), principalAdicShift_mul π m t, mul_comm (r (A k j))]

theorem principalMatrixShift_det_one_add (ht : t ≤ m) (X : Matrix ι ι B) :
    (1 + D X).det = 1 + Δ X.trace := by
  choose entries hentries using fun i j => Ideal.Quotient.mk_surjective (X i j)
  let Y : Matrix ι ι C := Matrix.of fun i j => principalAdicMk π (m + t) (entries i j)
  let a : C := principalAdicMk π (m + t) (π ^ m)
  have hae : Δ (1 : B) = a := by
    rw [← map_one (principalAdicMk π t), principalAdicShift_mk, mul_one]
  have hsq : a ^ 2 = 0 := by
    rw [pow_two, ← hae]
    exact principalAdicShift_mul_zero π ht 1 1
  have hy : D X = a • Y := by
    apply Matrix.ext
    intro i j
    change Δ (X i j) = a * principalAdicMk π (m + t) (entries i j)
    rw [← hentries i j, principalAdicShift_mk, map_mul]
  have htr : Y.trace * a = Δ X.trace := by
    calc
      Y.trace * a = (a • Y).trace := by rw [Matrix.trace_smul, smul_eq_mul, mul_comm]
      _ = _ := hy.symm ▸ principalMatrixShift_trace π m t X
  rw [hy, Matrix.det_one_add_smul, hsq, mul_zero, add_zero, htr]

variable (ht : t ≤ m)

private def principalMatrixExpElement (X : Matrix ι ι B) : GL ι C where
  val := 1 + D X
  inv := 1 - D X
  val_inv := by
    rw [mul_sub, add_mul, add_mul, one_mul, one_mul, mul_one, principalMatrixShift_mul_zero π m t ht]
    abel
  inv_val := by
    rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, principalMatrixShift_mul_zero π m t ht]
    abel

/-- The actual map \(X\mapsto 1+\pi^m X\), as a homomorphism. -/
def principalMatrixExp : Multiplicative (Matrix ι ι B) →* GL ι C where
  toFun x := principalMatrixExpElement π m t ht x.toAdd
  map_one' := Units.ext (by change 1 + D 0 = 1; rw [principalMatrixShift_zero, add_zero])
  map_mul' x y := Units.ext (by
    change 1 + D (x.toAdd + y.toAdd) = (1 + D x.toAdd) * (1 + D y.toAdd)
    rw [principalMatrixShift_add, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      principalMatrixShift_mul_zero π m t ht]
    abel)

local notation "exp" => principalMatrixExp π m t ht

theorem principalMatrixExp_reduces (X : Matrix ι ι B) : GeneralLinearGroup.map p (exp (Multiplicative.ofAdd X)) = 1 := by
  apply Units.ext
  change (p).mapMatrix (1 + D X) = 1
  rw [map_add, map_one]
  have h : (p).mapMatrix (D X) = 0 := Matrix.ext fun i j => principalAdicShift_reduce π m t (X i j)
  rw [h, add_zero]

theorem principalMatrixExp_range (A : GL ι C) :
    A ∈ Set.range exp ↔ GeneralLinearGroup.map p A = 1 := by
  constructor
  · rintro ⟨X, rfl⟩
    exact principalMatrixExp_reduces π m t ht X.toAdd
  · intro hA
    have h (i j : ι) : p ((A.val - 1) i j) = 0 := by
      have hval := congrArg (fun U : GL ι (PrincipalAdicQuotient π m) => U.val i j) hA
      change p (A.val i j) = (1 : Matrix ι ι (PrincipalAdicQuotient π m)) i j at hval
      have hentry : p ((1 : Matrix ι ι C) i j) = (1 : Matrix ι ι (PrincipalAdicQuotient π m)) i j :=
        congrArg (fun U : Matrix ι ι (PrincipalAdicQuotient π m) => U i j) (map_one (p).mapMatrix)
      rw [Matrix.sub_apply, map_sub, hval, hentry, sub_self]
    choose x hx using fun i j => (principalAdicShift_range π m t ((A.val - 1) i j)).mpr (h i j)
    let X : Matrix ι ι B := Matrix.of x
    have hX : D X = A.val - 1 := Matrix.ext hx
    refine ⟨Multiplicative.ofAdd X, Units.ext ?_⟩
    change 1 + D X = A.val
    exact (congrArg (fun Z : Matrix ι ι C => 1 + Z) hX).trans
      ((add_comm (1 : Matrix ι ι C) (A.val - 1)).trans (sub_add_cancel _ _))

theorem principalMatrixExp_det_iff [IsDomain R] (hπ : π ≠ 0) (X : Matrix ι ι B) :
    GeneralLinearGroup.det (exp (Multiplicative.ofAdd X)) = 1 ↔ X.trace = 0 := by
  have hdet : (GeneralLinearGroup.det (exp (Multiplicative.ofAdd X))).val = 1 + Δ X.trace :=
    principalMatrixShift_det_one_add π m t ht X
  rw [Units.ext_iff, hdet]
  constructor
  · intro h
    exact principalAdicShift_injective π hπ m t (by rw [map_zero]; exact add_left_cancel (h.trans (add_zero 1).symm))
  · intro h
    rw [h, map_zero, add_zero]
    rfl

theorem principalMatrixExp_injective [IsDomain R] (hπ : π ≠ 0) :
    Function.Injective (exp : Multiplicative (Matrix ι ι B) →* GL ι C) := by
  intro X Y h
  change X.toAdd = Y.toAdd
  have h' : (1 : Matrix ι ι C) + D X.toAdd = 1 + D Y.toAdd := congrArg Units.val h
  apply Matrix.ext
  intro i j
  exact principalAdicShift_injective π hπ m t (congrArg (fun Z : Matrix ι ι C => Z i j) (add_left_cancel h'))

theorem principalMatrixExp_conjugation (A : GL ι C) (X : Matrix ι ι B) :
    A * exp (Multiplicative.ofAdd X) =
      exp (Multiplicative.ofAdd (((GeneralLinearGroup.map r A).val * X) *
        ((GeneralLinearGroup.map r A)⁻¹).val)) * A := by
  let A₀ := GeneralLinearGroup.map r A
  have hinv : (A₀⁻¹).val * A₀.val = 1 := A₀.inv_val
  apply Units.ext
  change A.val * (1 + D X) = (1 + D ((A₀.val * X) * (A₀⁻¹).val)) * A.val
  rw [mul_add, add_mul, mul_one, one_mul, principalMatrixShift_commute_left,
    principalMatrixShift_commute_right]
  change A.val + D (A₀.val * X) = A.val + D ((A₀.val * X * (A₀⁻¹).val) * A₀.val)
  rw [mul_assoc (A₀.val * X), hinv, mul_one]

#print axioms principalMatrixExp
#print axioms principalMatrixExp_range
#print axioms principalMatrixExp_det_iff
#print axioms principalMatrixExp_injective
#print axioms principalMatrixExp_conjugation

end LiftingAudit
