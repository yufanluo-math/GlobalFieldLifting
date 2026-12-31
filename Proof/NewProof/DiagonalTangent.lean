module

public import NewProof.DiagonalLattice

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The tangent calculation for two factorizations

Multiplying a representative on the right by the underlying group matrix
turns the cocycle identity into the product rule, up to a multiple of that
matrix. Comparing entries proves the root compatibility relations.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix

variable {n G F : Type*} [DecidableEq n] [Fintype n] [Group G] [Field F]
    {σ : G →* GL n F} {f : G → Matrix n n F}
    {a b : G} {U V W Z : Matrix n n F} {i j k : n} {x : F}

theorem ad_fix_single {A : GL n F} (ha : A.val = transvection i j x)
    {p q : n} (hjp : j ≠ p) (hqi : q ≠ i) (y : F) :
    ad A (single p q y) = single p q y := by
  apply ad_eq_of_comm
  rw [ha, transvection, Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_of_ne _ _ _ _ hjp, single_mul_single_of_ne _ _ _ _ hqi]

theorem product_formula (hf : Crossed σ f) (ha : Congr (f a) U) (hb : Congr (f b) V)
    (hfix : ad (σ b) V = V) : Congr (f (a*b)) (U + ad (σ (a*b)) V) := by
  rw [map_mul, ad_mul, hfix]
  exact (hf a b).trans (ha.add (hb.ad_apply (σ a)))

theorem compare_products {A : GL n F} (he : Congr (U + ad A V) (W + ad A Z)) :
    ∃ c : F, U * A.val + A.val * V = W * A.val + A.val * Z + c • A.val := by
  obtain ⟨c, hc⟩ := he
  refine ⟨c, ?_⟩
  have he' := congrArg (fun Y : Matrix n n F => Y * A.val) hc
  simp only [ad, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one] at he'
  exact he'

theorem opposite_entries (hij : i ≠ j) (hx : x ≠ 0)
    {s : F} (hs : (1+x*x)*s = 1) {P : Matrix n n F}
    (hP : P = transvection i j x * transvection j i x) {u v c : F}
    (h : single i j (u*x) * P + P * single j i (v*x) =
      single j i (v*(x*s)) * P + P * single i j (u*(x*s)) + c • P) : u + v = 0 := by
  have hii : P i i = 1 + x*x := by
    simp [hP, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      hij.symm]
  have hij' : P i j = x := by
    simp [hP, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      hij, hij.symm]
  have hji : P j i = x := by
    simp [hP, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      hij, hij.symm]
  have hjj : P j j = 1 := by
    simp [hP, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      hij]
  have hc := congrArg (fun M : Matrix n n F => M i j) h
  simp only [Matrix.add_apply, Matrix.single_mul_apply_same, Matrix.mul_single_apply_same,
    Matrix.mul_single_apply_of_ne _ _ _ _ _ hij.symm,
    Matrix.single_mul_apply_of_ne _ _ _ _ _ hij, Matrix.smul_apply,
    smul_eq_mul, hij', hii, hjj] at hc
  have hc0 : c = 0 := by
    apply mul_right_cancel₀ hx
    rw [zero_mul]
    linear_combination -hc - u*x*hs
  have he := congrArg (fun M : Matrix n n F => M i i) h
  simp only [Matrix.add_apply, Matrix.single_mul_apply_same, Matrix.mul_single_apply_same,
    Matrix.mul_single_apply_of_ne _ _ _ _ _ hij,
    Matrix.single_mul_apply_of_ne _ _ _ _ _ hij, Matrix.smul_apply,
    smul_eq_mul, hij', hji, hc0, zero_mul] at he
  apply mul_right_cancel₀ (mul_ne_zero hx hx)
  rw [zero_mul]
  linear_combination he

theorem chain_entries (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (hx : x ≠ 0)
    {P : Matrix n n F} (hP : P = transvection i j x * transvection j k x)
    {u v w c : F} (h : single i j (u*x) * P + P * single j k (v*x) =
      single j k (v*x) * P + P * (single i j (u*x) + single i k (w*(x*x))) + c • P) :
    w = u + v := by
  have hii : P i i = 1 := by
    simp [hP, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      hij.symm, hik.symm]
  have hji : P j i = 0 := by
    simp [hP, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      hij, hij.symm, hik.symm]
  have hij' : P i j = x := by
    simp [hP, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      hij, hij.symm, hjk.symm]
  have hjk' : P j k = x := by
    simp [hP, transvection, Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
      hij, hjk]
  rw [Matrix.mul_add] at h
  have hc := congrArg (fun M : Matrix n n F => M i i) h
  simp only [Matrix.add_apply, Matrix.single_mul_apply_same,
    Matrix.mul_single_apply_of_ne _ _ _ _ _ hij,
    Matrix.mul_single_apply_of_ne _ _ _ _ _ hik,
    Matrix.single_mul_apply_of_ne _ _ _ _ _ hij, Matrix.smul_apply, smul_eq_mul, hii, hji] at hc
  have hc0 : c = 0 := by linear_combination -hc
  have he := congrArg (fun M : Matrix n n F => M i k) h
  simp only [Matrix.add_apply, Matrix.single_mul_apply_same, Matrix.mul_single_apply_same,
    Matrix.mul_single_apply_of_ne _ _ _ _ _ hjk.symm,
    Matrix.single_mul_apply_of_ne _ _ _ _ _ hij, Matrix.smul_apply,
    smul_eq_mul, hij', hjk', hii, hc0, zero_mul] at he
  apply mul_right_cancel₀ (mul_ne_zero hx hx)
  linear_combination -he

theorem chain_product (inj : Function.Injective σ)
    (hij : i ≠ j) (hik : i ≠ k)
    (ha : (σ a).val = transvection i j x) (hb : (σ b).val = transvection j k x)
    {d : G} (hd : (σ d).val = transvection i k (x*x)) : a*b = b*(a*d) := by
  apply inj
  apply Units.ext
  simp only [map_mul, Units.val_mul, ha, hb, hd, transvection, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm,
    single_mul_single_of_ne _ _ _ _ hik.symm,
    add_zero]
  abel

end NewProof.Diagonal
