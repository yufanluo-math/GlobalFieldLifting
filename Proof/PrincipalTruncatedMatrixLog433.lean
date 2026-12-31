module

public import PrincipalAdicDepthShift
public import TruncatedCubeSquareComparison433
public import TruncatedMatrixLogDerivative433

@[expose] public section


/-! The logarithmic cocycle through the original principal-adic
reductions, with comparison to the actual square representation. -/
noncomputable section

namespace LiftingAudit

open Matrix TruncatedPolynomialCube433 TruncatedCubeSquareComparison433

variable {k O : Type*} [CommRing k] [CommRing O] (π : O)

def uniformizerToPrincipalAdic433 (n : ℕ) :
    QuotientAt π n ≃+* PrincipalAdicQuotient π n :=
  Ideal.quotEquivOfEq (Ideal.span_singleton_pow π n).symm

@[simp] theorem uniformizerToPrincipalAdic_mk433 (n : ℕ) (u : O) :
    uniformizerToPrincipalAdic433 π n (uniformizerMk π n u) = principalAdicMk π n u := rfl

theorem uniformizerToPrincipalAdic_reduce433 (x : QuotientAt π 3) :
    uniformizerToPrincipalAdic433 π 2 (uniformizerReduce π x) =
      principalAdicReduce π (by decide : 2 ≤ 3) (uniformizerToPrincipalAdic433 π 3 x) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem polynomialSquareToPrincipalAdic_reduce433
    (e₃ : TruncatedPolynomialCube433.Ring k ≃+* QuotientAt π 3)
    (ht : e₃ (mk k Polynomial.X) = uniformizerMk π 3 π)
    (x : TruncatedPolynomialCube433.Ring k) :
    uniformizerToPrincipalAdic433 π 2 (squareEquiv π e₃ ht (reduceSquare k x)) =
      principalAdicReduce π (by decide : 2 ≤ 3) (uniformizerToPrincipalAdic433 π 3 (e₃ x)) := by
  rw [squareEquiv_reduce, uniformizerToPrincipalAdic_reduce433]

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

def nativePolynomialCubeRep433 {G : Type*} [Group G] {m : ℕ}
    (hm : 3 ≤ m) (e₃ : TruncatedPolynomialCube433.Ring k ≃+* QuotientAt π 3)
    (ρ : G →* GL ι (PrincipalAdicQuotient π m)) : G →* GL ι (TruncatedPolynomialCube433.Ring k) :=
  let compRing := e₃.trans (uniformizerToPrincipalAdic433 π 3)
  (GeneralLinearGroup.map compRing.symm.toRingHom).comp
    ((GeneralLinearGroup.map (principalAdicReduce π hm)).comp ρ)

theorem nativePolynomialCubeRep_reduce433 {G : Type*} [Group G] {m : ℕ}
    (hm : 3 ≤ m) (e₃ : TruncatedPolynomialCube433.Ring k ≃+* QuotientAt π 3)
    (ht : e₃ (mk k Polynomial.X) = uniformizerMk π 3 π)
    (ρ : G →* GL ι (PrincipalAdicQuotient π m)) (g : G) :
    GeneralLinearGroup.map
      ((squareEquiv π e₃ ht).trans (uniformizerToPrincipalAdic433 π 2)).toRingHom
      (linearGroupReduceSquare k ι (nativePolynomialCubeRep433 π ι hm e₃ ρ g)) =
        GeneralLinearGroup.map (principalAdicReduce π ((by decide : 2 ≤ 3).trans hm)) (ρ g) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  let a := (ρ g).val i j
  change uniformizerToPrincipalAdic433 π 2
    (squareEquiv π e₃ ht (reduceSquare k
      (e₃.symm ((uniformizerToPrincipalAdic433 π 3).symm (principalAdicReduce π hm a))))) =
    principalAdicReduce π ((by decide : 2 ≤ 3).trans hm) a
  rw [polynomialSquareToPrincipalAdic_reduce433, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply]
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a
  rw [← hb]
  rfl

theorem nativePolynomialLog_cocycle433 {G : Type*} [Group G] {m : ℕ}
    (hm : 3 ≤ m) (e₃ : TruncatedPolynomialCube433.Ring k ≃+* QuotientAt π 3)
    (ρ : G →* GL ι (PrincipalAdicQuotient π m)) (g h : G) :
    let P := nativePolynomialCubeRep433 π ι hm e₃ ρ
    let log := matrixLogDerivativeSquare k ι ∘ P
    let r₂ := linearGroupReduceSquare k ι ∘ P
    log (g * h) = log g + (r₂ g).val * log h * ((r₂ g)⁻¹).val :=
  matrixLogDerivativeSquare_comp_cocycle k ι (nativePolynomialCubeRep433 π ι hm e₃ ρ) g h

#print axioms polynomialSquareToPrincipalAdic_reduce433
#print axioms nativePolynomialCubeRep_reduce433
#print axioms nativePolynomialLog_cocycle433

end LiftingAudit
