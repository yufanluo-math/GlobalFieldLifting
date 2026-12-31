module

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

@[expose] public section


noncomputable section

namespace LiftingAudit.DepthControlledDiagonalPair

open Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- The diagonal which multiplies the i-coordinate by d, the
    j-coordinate by its inverse and every other coordinate by 1. -/
def pairDiagonal (i j : n) (d : Rˣ) : Matrix n n R :=
  diagonal fun k => if k = i then (d : R) else if k = j then (d⁻¹ : Rˣ).val else 1

omit [Fintype n] in
theorem pairDiagonal_eq_singles {i j : n} (hij : i ≠ j) (d : Rˣ) :
    pairDiagonal i j d = 1 + single i i ((d : R) - 1) + single j j ((d⁻¹ : Rˣ).val - 1) := by
  ext a b
  by_cases hab : a = b
  · subst b
    by_cases hai : a = i
    · subst a
      simp [pairDiagonal, hij.symm, Matrix.single]
    · by_cases haj : a = j
      · subst a
        simp [pairDiagonal, hij, hij.symm, Matrix.single]
      · have hia : i ≠ a := Ne.symm hai
        have hja : j ≠ a := Ne.symm haj
        simp [pairDiagonal, hai, haj, hia, hja, Matrix.single]
  · simp [pairDiagonal, hab, Matrix.single]
    aesop

private theorem offDiagonalCancel (a x y w : R) (h : (1 + x*y) * w = 1) :
    a + -(a*w) + (-(a*w))*(x*y) = 0 := by
  calc
    _ = a - a * ((1+x*y)*w) := by ring
    _ = 0 := by rw [h, mul_one, sub_self]

/-- Literal Gauss identity with unit inverses. The four elementary
    coefficients lie in the same ideals as x and y respectively. -/
theorem pairDiagonal_four_transvections {i j : n} (hij : i ≠ j)
    (d : Rˣ) (x y : R) (hd : (d : R) = 1 + x*y) :
    pairDiagonal i j d =
      transvection j i (-(y*(d⁻¹ : Rˣ).val)) * transvection i j x * transvection j i y *
        transvection i j (-(x*(d⁻¹ : Rˣ).val)) := by
  let w : R := (d⁻¹ : Rˣ).val
  have hw : (1+x*y)*w = 1 := hd ▸ d.mul_inv
  have hxx : -(y*w)*x = w-1 := by
    calc
      _ = w - (1+x*y)*w := by ring
      _ = w - 1 := by rw [hw]
  have hfirst : transvection i j x * transvection j i y =
      1 + single i j x + single j i y + single i i (x*y) := by
    simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      single_mul_single_same]
    abel
  have hleft : transvection j i (-(y*w)) * (transvection i j x * transvection j i y) =
      1 + single i j x + single i i (x*y) + single j j (w-1) := by
    rw [hfirst]
    simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij, add_zero, hxx]
    calc
      _ = (1 + single i j x + single i i (x*y) + single j j (w-1)) +
          ((single j i y + single j i (-(y*w))) + single j i ((-(y*w))*(x*y))) := by abel
      _ = _ := by
        rw [← single_add j i, ← single_add j i, offDiagonalCancel _ _ _ _ hw,
          single_zero, add_zero]
  change pairDiagonal i j d =
    transvection j i (-(y*w)) * transvection i j x * transvection j i y * transvection i j (-(x*w))
  rw [Matrix.mul_assoc (transvection j i (-(y*w))) (transvection i j x) (transvection j i y),
    hleft, pairDiagonal_eq_singles hij, hd, add_sub_cancel_left]
  symm
  simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm, add_zero]
  calc
    _ = (1 + single i i (x*y) + single j j (w-1)) +
        ((single i j x + single i j (-(x*w))) + single i j ((-(x*w))*(x*y))) := by
      rw [mul_comm (x*y) (-(x*w))]
      abel
    _ = _ := by
      rw [← single_add i j, ← single_add i j, offDiagonalCancel _ _ _ _ hw,
        single_zero, add_zero]

/-- A diagonal unit differing from 1 by a product of two uniformizer
    powers has a four-transvection expression at the two respective depths. -/
theorem pairDiagonal_at_depths {i j : n} (hij : i ≠ j) (d : Rˣ)
    (π : R) (a b : ℕ) (hd : (d : R) - 1 ∈ Ideal.span {π^(a+b)}) :
    ∃ x y : R, x ∈ Ideal.span {π^a} ∧ y ∈ Ideal.span {π^b} ∧
      -(x*(d⁻¹ : Rˣ).val) ∈ Ideal.span {π^a} ∧
      -(y*(d⁻¹ : Rˣ).val) ∈ Ideal.span {π^b} ∧
      pairDiagonal i j d =
        transvection j i (-(y*(d⁻¹ : Rˣ).val)) * transvection i j x * transvection j i y *
          transvection i j (-(x*(d⁻¹ : Rˣ).val)) := by
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hd
  let x := π^a
  let y := π^b*z
  have hx : x ∈ Ideal.span {π^a} := Ideal.subset_span (Set.mem_singleton x)
  have hy : y ∈ Ideal.span {π^b} := Ideal.mem_span_singleton.mpr ⟨z, rfl⟩
  have hxy : (d : R) = 1 + x*y := by
    calc
      _ = ((d : R) - 1) + 1 := by rw [sub_add_cancel]
      _ = 1 + x*y := by rw [hz, pow_add, mul_assoc, add_comm]
  refine ⟨x, y, hx, hy, ?_, ?_, pairDiagonal_four_transvections hij d x y hxy⟩
  · exact (Ideal.span {π^a}).neg_mem (Ideal.mul_mem_right _ _ hx)
  · exact (Ideal.span {π^b}).neg_mem (Ideal.mul_mem_right _ _ hy)

#print axioms pairDiagonal_four_transvections
#print axioms pairDiagonal_at_depths

end LiftingAudit.DepthControlledDiagonalPair
