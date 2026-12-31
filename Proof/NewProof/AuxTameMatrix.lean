module

public import NewProof.GradedRegularMatrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Diagonal Frobenius and root inertia

We work directly in the given integral basis. The off-diagonal
coboundary formula will account for the full cost of dividing by
eigenvalue differences.
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] {i j : I}

abbrev N (i j : I) : Matrix I I R := Matrix.single i j 1

def X (x : I → Rˣ) : GL I R where
  val := diagonal fun a => (x a : R)
  inv := diagonal fun a => ((x a)⁻¹ : Rˣ).val
  val_inv := by rw [diagonal_mul_diagonal]; simp
  inv_val := by rw [diagonal_mul_diagonal]; simp

def Y (h : i ≠ j) (y : R) : GL I R where
  val := transvection i j y
  inv := transvection i j (-y)
  val_inv := by rw [transvection_mul_transvection_same _ _ h,add_neg_cancel]; simp
  inv_val := by rw [transvection_mul_transvection_same _ _ h,neg_add_cancel]; simp

theorem Y_val (h : i ≠ j) (y : R) :
    (Y h y).val = 1 + y • N i j := by
  change 1 + single i j y = _
  rw [N,smul_single,smul_eq_mul,mul_one]

theorem Y_mul (h : i ≠ j) (y z : R) :
    Y h y * Y h z = Y h (y + z) :=
  Units.ext (transvection_mul_transvection_same _ _ h _ _)

theorem Y_det (h : i ≠ j) (y : R) :
    GeneralLinearGroup.det (Y h y) = 1 :=
  Units.ext (det_transvection_of_ne _ _ h _)

theorem X_det (x : I → Rˣ) :
    GeneralLinearGroup.det (X x) = ∏ a, x a := by
  apply Units.ext
  change (diagonal (fun a => (x a : R))).det = Units.coeHom R (∏ a, x a)
  rw [det_diagonal,map_prod]; rfl

theorem X_mul (x u : I → Rˣ) : X (u*x) = X u * X x := by
  apply Units.ext
  exact (diagonal_mul_diagonal (fun a => (u a : R)) (fun a => (x a : R))).symm

theorem tame (h : i ≠ j) {x : I → Rˣ} (hd : (∏ a, x a) = 1)
    {q : ℕ} (hr : (x i : R) = (q:R) * (x j : R)) (y : R) :
    X x * Y h y * (X x)⁻¹ = Y h y ^ q := by
  have hx : X x = SpecialLinearGroup.toGL (Graded.diagonalSL x hd) := Units.ext rfl
  have hy : Y h y = SpecialLinearGroup.toGL (SpecialLinearGroup.transvection h y) := Units.ext rfl
  rw [hx,hy]
  exact Graded.tame_diagonal hd hr h y

def cob (V : GL I R) : Matrix I I R →ₗ[R] Matrix I I R where
  toFun A := A - V.val * A * V⁻¹.val
  map_add' A B := by rw [mul_add,add_mul]; abel
  map_smul' a A := by rw [RingHom.id_apply,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

def ratio (x : I → Rˣ) (a b : I) : R := 1 - (x a : R) * ((x b)⁻¹ : Rˣ).val

theorem cob_X (x : I → Rˣ) (A : Matrix I I R) (a b : I) :
    cob (X x) A a b = ratio x a b * A a b := by
  change (A - diagonal (fun i => (x i : R)) * A *
    diagonal (fun i => ((x i)⁻¹ : Rˣ).val)) a b = _
  rw [Matrix.sub_apply,mul_diagonal,diagonal_mul,ratio]
  ring

theorem cob_X_diag (x : I → Rˣ) (A : Matrix I I R) (a : I) :
    cob (X x) A a a = 0 := by
  rw [cob_X,ratio,Units.mul_inv,sub_self,zero_mul]

theorem cob_Y_diag (h : i ≠ j) (y : R) (d : I → R) :
    cob (Y h y) (diagonal d) = (y * (d i - d j)) • N i j := by
  have he : N i j * N i j = (0 : Matrix I I R) := by
    exact single_mul_single_of_ne _ _ _ _ h.symm _
  have hd₁ : N i j * diagonal d = d j • N i j := by
    ext a b
    rw [mul_diagonal,Matrix.smul_apply]
    by_cases hab : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := hab; simp [N]
    · rw [N,single_apply_of_ne _ _ _ _ _ hab,zero_mul,smul_zero]
  have hd₂ : diagonal d * N i j = d i • N i j := by
    ext a b
    rw [diagonal_mul,Matrix.smul_apply]
    by_cases hab : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := hab; rfl
    · rw [N,single_apply_of_ne _ _ _ _ _ hab,mul_zero,smul_zero]
  change diagonal d - (Y h y).val * diagonal d * (Y h (-y)).val = _
  rw [Y_val,Y_val,add_mul,one_mul,Matrix.smul_mul,hd₁,mul_add,mul_one,Matrix.mul_smul,
    add_mul,hd₂,Matrix.smul_mul,Matrix.smul_mul,he,smul_zero,smul_zero,add_zero,
    smul_smul,smul_smul,mul_sub,sub_smul,neg_mul,neg_smul]
  abel

#print axioms cob_Y_diag
end NewProof.AuxTame
