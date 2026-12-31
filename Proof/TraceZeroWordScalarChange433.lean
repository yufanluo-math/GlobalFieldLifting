module

public import TraceZeroTransvectionWord433
public import Mathlib.Tactic.FinCases

@[expose] public section


/-! Identifying the matrix coefficients of the same elementary word
before and after scalar extension. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k l I : Type*} [Field k] [Field l] [Fintype I] [DecidableEq I]

local notation "Mat" R:max => Matrix I I R
local notation "sl" R:max => LinearMap.ker (Matrix.traceLinearMap I R R)
local notation "Directions" R:max => {P : Mat R // P * P = 0}

def traceZeroMatrixScalarChange433 (φ : k →+* l) : sl k →ₛₗ[φ] sl l where
  toFun X := ⟨(X : Mat k).map φ, by
    change ((X : Mat k).map φ).trace = 0
    have hz : (X : Mat k).trace = 0 := X.property
    rw [← AddMonoidHom.map_trace, hz, map_zero]⟩
  map_add' X Y := by
    apply Subtype.ext
    ext i j
    exact map_add φ ((X : Mat k) i j) ((Y : Mat k) i j)
  map_smul' a X := by
    apply Subtype.ext
    ext i j
    exact map_mul φ a ((X : Mat k) i j)

def traceZeroDirectionScalarChange433 (φ : k →+* l) (P : Directions k) : Directions l :=
  ⟨P.val.map φ, by
    rw [← Matrix.map_mul, P.property]
    ext i j
    exact map_zero φ⟩

theorem traceZeroConjugationCoefficient_scalarChange433 (φ : k →+* l)
    (P : Directions k) (r : Fin 3) (X : sl k) :
    traceZeroMatrixScalarChange433 φ (traceZeroConjugationCoefficient433 P.val P.property r X) =
      traceZeroConjugationCoefficient433 (traceZeroDirectionScalarChange433 φ P).val
        (traceZeroDirectionScalarChange433 φ P).property r (traceZeroMatrixScalarChange433 φ X) := by
  apply Subtype.ext
  fin_cases r
  · rfl
  · change (P.val * (X : Mat k) - (X : Mat k) * P.val).map φ =
      P.val.map φ * (X : Mat k).map φ - (X : Mat k).map φ * P.val.map φ
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    ext i j
    exact map_sub φ _ _
  · change (-(P.val * (X : Mat k) * P.val)).map φ =
      -(P.val.map φ * (X : Mat k).map φ * P.val.map φ)
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    ext i j
    exact map_neg φ _

theorem traceZeroTransvectionWordCoeff_scalarChange433 (φ : k →+* l) :
    ∀ (n : ℕ) (P : Fin n → Directions k) (r : Fin n → Fin 3) (X : sl k),
      traceZeroMatrixScalarChange433 φ (traceZeroTransvectionWordCoeff433 P r X) =
        traceZeroTransvectionWordCoeff433 (fun i => traceZeroDirectionScalarChange433 φ (P i)) r
          (traceZeroMatrixScalarChange433 φ X) := by
  intro n
  induction n with
  | zero => intro P r X; rfl
  | succ n ih =>
    intro P r X
    change traceZeroMatrixScalarChange433 φ (traceZeroConjugationCoefficient433 (P 0).val (P 0).property
          (r 0) (traceZeroTransvectionWordCoeff433 (Fin.tail P) (Fin.tail r) X)) = _
    rw [traceZeroConjugationCoefficient_scalarChange433, ih]
    rfl

#print axioms traceZeroMatrixScalarChange433
#print axioms traceZeroDirectionScalarChange433
#print axioms traceZeroConjugationCoefficient_scalarChange433
#print axioms traceZeroTransvectionWordCoeff_scalarChange433

end LiftingAudit
