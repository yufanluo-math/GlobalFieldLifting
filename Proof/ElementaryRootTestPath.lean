module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section


/-! Two nonzero matrix-coefficient tests on conjugates can use one
integral frame whenever the separate frames are elementary words.
The path has entries and inverse entries over the polynomial ring. -/

namespace LiftingAudit

noncomputable section

open Matrix Polynomial

variable {I R S : Type*} [Fintype I] [DecidableEq I] [CommRing R] [CommRing S]

private theorem map_special_transvection (q : R →+* S) {i j : I} (h : i ≠ j) (a : R) :
    SpecialLinearGroup.map q (SpecialLinearGroup.transvection h a) =
      SpecialLinearGroup.transvection h (q a) := by
  apply Subtype.ext
  change q.mapMatrix (Matrix.transvection i j a) = Matrix.transvection i j (q a)
  rw [Matrix.transvection, Matrix.transvection, map_add, map_one]
  congr 1
  ext x y
  by_cases hx : i = x <;> by_cases hy : j = y <;> simp [Matrix.single, hx, hy]

def scaledElementaryWord (T : List (TransvectionStruct I R)) (x : R) : SpecialLinearGroup I R :=
  (T.map fun t => SpecialLinearGroup.transvection t.hij (t.c * x)).prod

@[simp] theorem scaledElementaryWord_zero (T : List (TransvectionStruct I R)) :
    scaledElementaryWord T 0 = 1 := by
  induction T with
  | nil => rfl
  | cons t T ih => simp [scaledElementaryWord]

@[simp] theorem scaledElementaryWord_one (T : List (TransvectionStruct I R)) :
    scaledElementaryWord T 1 = (T.map TransvectionStruct.toSpecialLinearGroup).prod := by
  simp only [scaledElementaryWord, mul_one]
  rfl

private def polynomialElementaryWord (T : List (TransvectionStruct I R)) (x : R[X]) :
    SpecialLinearGroup I R[X] :=
  (T.map fun t => SpecialLinearGroup.transvection t.hij (C t.c * x)).prod

private theorem eval_polynomialElementaryWord (T : List (TransvectionStruct I R))
    (x : R[X]) (a : R) :
    SpecialLinearGroup.map (evalRingHom a) (polynomialElementaryWord T x) =
      scaledElementaryWord T (x.eval a) := by
  induction T with
  | nil =>
    change SpecialLinearGroup.map (evalRingHom a) 1 = 1
    exact map_one _
  | cons t T ih =>
    change SpecialLinearGroup.map (evalRingHom a)
      (SpecialLinearGroup.transvection t.hij (C t.c * x) * polynomialElementaryWord T x) =
      SpecialLinearGroup.transvection t.hij (t.c * x.eval a) * scaledElementaryWord T (x.eval a)
    rw [map_mul, map_special_transvection, ih]
    simp

def conjugateMatrix (g : SpecialLinearGroup I R) (A : Matrix I I R) : Matrix I I R :=
  g.1 * A * g⁻¹.1

private theorem map_conjugateMatrix (q : R →+* S) (g : SpecialLinearGroup I R)
    (A : Matrix I I R) :
    q.mapMatrix (conjugateMatrix g A) =
      conjugateMatrix (SpecialLinearGroup.map q g) (q.mapMatrix A) := by
  rw [conjugateMatrix, map_mul, map_mul, conjugateMatrix, ← map_inv]
  rfl

def weightedMatrixEntries (B A : Matrix I I R) : R := ∑ i, ∑ j, B i j * A i j

private theorem map_weightedMatrixEntries (q : R →+* S) (B A : Matrix I I R) :
    q (weightedMatrixEntries B A) = weightedMatrixEntries (q.mapMatrix B) (q.mapMatrix A) := by
  simp [weightedMatrixEntries, map_sum, map_mul]

theorem exists_simultaneous_elementary_root_tests [IsDomain R] [Infinite R]
    (A N B D : Matrix I I R) (T₀ T₁ : List (TransvectionStruct I R))
    (hf : weightedMatrixEntries B (conjugateMatrix (scaledElementaryWord T₀ 1) A) ≠ 0)
    (hg : weightedMatrixEntries D (conjugateMatrix (scaledElementaryWord T₁ 1) N) ≠ 0) :
    ∃ g : SpecialLinearGroup I R,
      weightedMatrixEntries B (conjugateMatrix g A) ≠ 0 ∧
        weightedMatrixEntries D (conjugateMatrix g N) ≠ 0 := by
  let path := polynomialElementaryWord T₀ (1 - X) * polynomialElementaryWord T₁ X
  let P (W M : Matrix I I R) :=
    weightedMatrixEntries ((C : R →+* R[X]).mapMatrix W)
      (conjugateMatrix path ((C : R →+* R[X]).mapMatrix M))
  let g (a : R) := scaledElementaryWord T₀ (1 - a) * scaledElementaryWord T₁ a
  have heval (W M : Matrix I I R) (a : R) :
      (P W M).eval a = weightedMatrixEntries W (conjugateMatrix (g a) M) := by
    change (evalRingHom a) (weightedMatrixEntries _ _) = _
    rw [map_weightedMatrixEntries, map_conjugateMatrix]
    have hc (L : Matrix I I R) :
        (evalRingHom a).mapMatrix ((C : R →+* R[X]).mapMatrix L) = L := by
      ext i j
      exact eval_C
    rw [hc, hc]
    dsimp only [path, g]
    rw [map_mul, eval_polynomialElementaryWord, eval_polynomialElementaryWord]
    simp
  have hf' : P B A ≠ 0 := by
    intro h
    apply hf
    have hh := heval B A 0
    rw [h, eval_zero] at hh
    simpa [g] using hh.symm
  have hg' : P D N ≠ 0 := by
    intro h
    apply hg
    have hh := heval D N 1
    rw [h, eval_zero] at hh
    simpa [g] using hh.symm
  have hex : ∃ a : R, ((P B A) * (P D N)).eval a ≠ 0 := by
    by_contra! h
    exact (mul_ne_zero hf' hg') (Polynomial.zero_of_eval_zero _ h)
  obtain ⟨a, ha⟩ := hex
  rw [eval_mul, heval, heval] at ha
  exact ⟨g a, left_ne_zero_of_mul ha, right_ne_zero_of_mul ha⟩

#print axioms exists_simultaneous_elementary_root_tests

end

end LiftingAudit
