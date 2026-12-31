module

public import NewProof.ElementaryKernel
public import NewProof.GradedQuotient

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The whole congruence kernel in the variable-width step is
elementary abelian. In particular the calculation is valid in residual
characteristic two, with arbitrary matrix size. -/
noncomputable section
namespace NewProof.Moving
open Matrix NewProof.Graded
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {I : Ideal R} {a w p : ℕ}


omit [Fintype ι] [DecidableEq ι] in
theorem deep_zero {M : Matrix ι ι R} (nil : I ^ a = ⊥) (h : Deep I a M) : M = 0 := by
  ext i j
  have e := h i j
  rwa [nil,Ideal.mem_bot] at e

omit [DecidableEq ι] in
theorem product_zero (nil : I ^ (a+w) = ⊥) {M N : Matrix ι ι R}
    (ha : Deep I a M) (hw : Deep I w N) : M*N = 0 := deep_zero nil (ha.mul hw)

theorem layers_commute (nil : I ^ (a+w) = ⊥) {A B : GL ι R}
    (ha : A ∈ principal I a) (hb : B ∈ principal I w) : A * B = B * A := by
  have e := product_zero nil (mem_principal.mp ha) (mem_principal.mp hb)
  have e' := product_zero (show I^(w+a) = ⊥ by rw [Nat.add_comm,nil])
    (mem_principal.mp hb) (mem_principal.mp ha)
  apply Units.ext
  rw [Units.val_mul,Units.val_mul]
  rw [sub_mul,mul_sub,one_mul,mul_one,sub_eq_zero] at e e'
  rw [sub_eq_iff_eq_add.mp e,sub_eq_iff_eq_add.mp e']
  abel

theorem power_identity (nil : I ^ (a+a) = ⊥) {A : GL ι R}
    (ha : A ∈ principal I a) (n : ℕ) :
    (A^n).val - 1 = n • (A.val-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := product_zero nil (mem_principal.mp ((principal I a).pow_mem ha n))
      (mem_principal.mp ha)
    rw [sub_mul,mul_sub,one_mul,mul_one,sub_eq_zero] at e
    rw [pow_succ,Units.val_mul,sub_eq_iff_eq_add.mp e,succ_nsmul,← ih]
    abel

theorem gamma_elementary (I : Ideal R) (a w : ℕ) (small : w ≤ a) (nil : I ^ (a+w) = ⊥)
    (hp : (p : R) ∈ I^w) : Elementary (gamma (ι := ι) I a) p := by
  have same : I ^ (a+a) = ⊥ := bot_unique ((Ideal.pow_le_pow_right
    (Nat.add_le_add_left small a)).trans nil.le)
  refine ⟨fun _ hx _ hy => layers_commute same (gamma_principal hx) (gamma_principal hy),?_⟩
  intro x hx
  have h := gamma_principal hx
  apply Units.ext
  rw [Units.val_one,← sub_eq_zero,power_identity same h]
  ext i j
  rw [Matrix.smul_apply,← Nat.cast_smul_eq_nsmul R,smul_eq_mul]
  have e := Ideal.mul_mem_mul hp (mem_principal.mp h i j)
  rwa [← pow_add,Nat.add_comm w a,nil,Ideal.mem_bot] at e

#print axioms layers_commute
#print axioms gamma_elementary
end NewProof.Moving
end
