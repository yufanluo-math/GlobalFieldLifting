module

public import TruncatedPolynomialDerivative433

@[expose] public section


/-! Compatibility of the literal square quotients with a cubic comparison
sending the polynomial variable to the uniformizer. -/
noncomputable section

namespace TruncatedCubeSquareComparison433

open TruncatedPolynomialCube433

variable {k O : Type*} [CommRing k] [CommRing O]

def uniformizerIdeal (π : O) (n : ℕ) : Ideal O := Ideal.span {π ^ n}

abbrev QuotientAt (π : O) (n : ℕ) := O ⧸ uniformizerIdeal π n

def uniformizerMk (π : O) (n : ℕ) : O →+* QuotientAt π n :=
  Ideal.Quotient.mk (uniformizerIdeal π n)

theorem uniformizer_cube_le_square (π : O) : uniformizerIdeal π 3 ≤ uniformizerIdeal π 2 := by
  apply Ideal.span_le.mpr
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact Ideal.mem_span_singleton.mpr ⟨π, pow_succ _ 2⟩

def uniformizerReduce (π : O) : QuotientAt π 3 →+* QuotientAt π 2 :=
  Ideal.Quotient.factor (uniformizer_cube_le_square π)

@[simp] theorem uniformizerReduce_mk (π a : O) :
    uniformizerReduce π (uniformizerMk π 3 a) = uniformizerMk π 2 a := rfl

@[simp] theorem uniformizerMk_square (π : O) : uniformizerMk π 2 π ^ 2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

variable (π : O) (e₃ : TruncatedPolynomialCube433.Ring k ≃+* QuotientAt π 3)
variable (hπ : e₃ (mk k Polynomial.X) = uniformizerMk π 3 π)

def toUniformizerSquare : Square k →+* QuotientAt π 2 :=
  Ideal.Quotient.lift (squareIdeal k)
    ((uniformizerReduce π).comp (e₃.toRingHom.comp (mk k))) (by
      have hle : squareIdeal k ≤
          RingHom.ker ((uniformizerReduce π).comp (e₃.toRingHom.comp (mk k))) := by
        apply Ideal.span_le.mpr
        intro f hf
        obtain rfl := Set.mem_singleton_iff.mp hf
        change uniformizerReduce π (e₃ (mk k (Polynomial.X ^ 2))) = 0
        rw [map_pow, map_pow, hπ, map_pow, uniformizerReduce_mk, uniformizerMk_square]
      exact fun f hf => RingHom.mem_ker.mp (hle hf))

@[simp] theorem toUniformizerSquare_reduce (x : TruncatedPolynomialCube433.Ring k) :
    toUniformizerSquare π e₃ hπ (reduceSquare k x) = uniformizerReduce π (e₃ x) := by
  induction x using Quotient.inductionOn'
  rfl

def fromUniformizerSquare : QuotientAt π 2 →+* Square k :=
  Ideal.Quotient.lift (uniformizerIdeal π 2)
    ((reduceSquare k).comp (e₃.symm.toRingHom.comp (uniformizerMk π 3))) (by
      have hle : uniformizerIdeal π 2 ≤
          RingHom.ker ((reduceSquare k).comp (e₃.symm.toRingHom.comp (uniformizerMk π 3))) := by
        apply Ideal.span_le.mpr
        intro a ha
        obtain rfl := Set.mem_singleton_iff.mp ha
        change reduceSquare k (e₃.symm (uniformizerMk π 3 (π ^ 2))) = 0
        rw [map_pow, ← hπ, map_pow, RingEquiv.symm_apply_apply, map_pow,
          reduceSquare_mk, square_mk_X_sq]
      exact fun a ha => RingHom.mem_ker.mp (hle ha))

@[simp] theorem fromUniformizerSquare_reduce (x : QuotientAt π 3) :
    fromUniformizerSquare π e₃ hπ (uniformizerReduce π x) =
      reduceSquare k (e₃.symm x) := by
  induction x using Quotient.inductionOn'
  rfl

def squareEquiv : Square k ≃+* QuotientAt π 2 :=
  { toUniformizerSquare π e₃ hπ with
    invFun := fromUniformizerSquare π e₃ hπ
    left_inv := by
      intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      change
        fromUniformizerSquare π e₃ hπ
          (toUniformizerSquare π e₃ hπ (reduceSquare k (mk k f))) =
          reduceSquare k (mk k f)
      rw [toUniformizerSquare_reduce, fromUniformizerSquare_reduce,
        RingEquiv.symm_apply_apply]
    right_inv := by
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      change
        toUniformizerSquare π e₃ hπ
          (fromUniformizerSquare π e₃ hπ (uniformizerReduce π (uniformizerMk π 3 a))) =
          uniformizerReduce π (uniformizerMk π 3 a)
      rw [fromUniformizerSquare_reduce, toUniformizerSquare_reduce,
        RingEquiv.apply_symm_apply] }

@[simp] theorem squareEquiv_reduce (x : TruncatedPolynomialCube433.Ring k) :
    squareEquiv π e₃ hπ (reduceSquare k x) = uniformizerReduce π (e₃ x) :=
  toUniformizerSquare_reduce π e₃ hπ x

theorem squareEquiv_mk_X :
    squareEquiv π e₃ hπ (mkSquare k Polynomial.X) = uniformizerMk π 2 π := by
  change squareEquiv π e₃ hπ (reduceSquare k (mk k Polynomial.X)) = _
  rw [squareEquiv_reduce, hπ, uniformizerReduce_mk]

#print axioms squareEquiv
#print axioms squareEquiv_reduce
#print axioms squareEquiv_mk_X

end TruncatedCubeSquareComparison433
