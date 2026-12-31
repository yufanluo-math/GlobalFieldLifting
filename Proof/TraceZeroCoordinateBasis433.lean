module

public import TraceZeroWordScalarChange433
public import Mathlib.LinearAlgebra.StdBasis

@[expose] public section


/-! The actual trace-zero matrices have a scalar-independent coordinate
basis obtained by deleting one diagonal entry. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option quotPrecheck false

variable {k l I : Type*} [Field k] [Field l] [Fintype I] [DecidableEq I]

local notation "Mat" R:max => Matrix I I R
local notation "sl" R:max => LinearMap.ker (Matrix.traceLinearMap I R R)

abbrev TraceZeroCoordinate433 (a : I) := {ij : I × I // ij ≠ (a, a)}

private def traceZeroCoordinateDiagonalSum433 (a : I) (v : TraceZeroCoordinate433 a → k) : k :=
  ∑ i : I, if h : i = a then 0 else v ⟨(i, i), fun e => h (congrArg Prod.fst e)⟩

private def traceZeroCoordinateFill433 (a : I) (v : TraceZeroCoordinate433 a → k) : Mat k :=
  fun i j => if h : (i, j) = (a, a) then -traceZeroCoordinateDiagonalSum433 a v else v ⟨(i, j), h⟩

private theorem traceZeroCoordinateFill_trace433 (a : I) (v : TraceZeroCoordinate433 a → k) :
    (traceZeroCoordinateFill433 a v).trace = 0 := by
  have h (i : I) : traceZeroCoordinateFill433 a v i i =
      (if i = a then -traceZeroCoordinateDiagonalSum433 a v else 0) +
        (if h : i = a then 0 else v ⟨(i, i), fun e => h (congrArg Prod.fst e)⟩) := by
    by_cases hi : i = a
    · subst i
      simp [traceZeroCoordinateFill433]
    · have hp : (i, i) ≠ (a, a) := fun e => hi (congrArg Prod.fst e)
      simp [traceZeroCoordinateFill433, hp, hi]
  change (∑ i, traceZeroCoordinateFill433 a v i i) = 0
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  change (∑ i : I, if i = a then -traceZeroCoordinateDiagonalSum433 a v else 0) +
    traceZeroCoordinateDiagonalSum433 a v = 0
  simp

private theorem traceZeroCoordinate_traceEntry433 (a : I) (X : sl k) :
    -traceZeroCoordinateDiagonalSum433 a (fun ij => (X : Mat k) ij.val.1 ij.val.2) = (X : Mat k) a a := by
  have he (i : I) : (X : Mat k) i i =
      (if i = a then (X : Mat k) a a else 0) + (if i = a then 0 else (X : Mat k) i i) := by
    by_cases hi : i = a
    · subst i
      simp
    · simp [hi]
  have hz : (∑ i : I, (X : Mat k) i i) = 0 := X.property
  have hs : (∑ i : I, (X : Mat k) i i) =
      (∑ i : I, if i = a then (X : Mat k) a a else 0) +
        (∑ i : I, if i = a then 0 else (X : Mat k) i i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => he i
  rw [hs] at hz
  have hsum : (∑ i : I, if i = a then 0 else (X : Mat k) i i) =
      traceZeroCoordinateDiagonalSum433 a (fun ij => (X : Mat k) ij.val.1 ij.val.2) := by
    unfold traceZeroCoordinateDiagonalSum433
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i = a <;> simp [hi]
  rw [hsum] at hz
  have heq : (X : Mat k) a a + traceZeroCoordinateDiagonalSum433 a
      (fun ij => (X : Mat k) ij.val.1 ij.val.2) = 0 := by simpa using hz
  exact (eq_neg_of_add_eq_zero_left heq).symm

def traceZeroCoordinateEquiv433 (a : I) : sl k ≃ₗ[k] (TraceZeroCoordinate433 a → k) where
  toFun X ij := (X : Mat k) ij.val.1 ij.val.2
  invFun v := ⟨traceZeroCoordinateFill433 a v, traceZeroCoordinateFill_trace433 a v⟩
  left_inv X := by
    apply Subtype.ext
    ext i j
    change traceZeroCoordinateFill433 a (fun ij => (X : Mat k) ij.val.1 ij.val.2) i j = (X : Mat k) i j
    by_cases h : (i, j) = (a, a)
    · have hi : i = a := congrArg Prod.fst h
      have hj : j = a := congrArg Prod.snd h
      subst i
      subst j
      simpa [traceZeroCoordinateFill433] using traceZeroCoordinate_traceEntry433 a X
    · simp only [traceZeroCoordinateFill433, dif_neg h]
  right_inv v := by
    funext ij
    change traceZeroCoordinateFill433 a v ij.val.1 ij.val.2 = v ij
    have h : (ij.val.1, ij.val.2) ≠ (a, a) := ij.property
    simp only [traceZeroCoordinateFill433, dif_neg h]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem traceZeroCoordinateScalarChange433 (φ : k →+* l) (a : I) (X : sl k) (ij : TraceZeroCoordinate433 a) :
    traceZeroCoordinateEquiv433 a (traceZeroMatrixScalarChange433 φ X) ij =
      φ (traceZeroCoordinateEquiv433 a X ij) := rfl

def traceZeroCoordinateBasis433 (a : I) : Module.Basis (TraceZeroCoordinate433 a) k (sl k) :=
  (Pi.basisFun k (TraceZeroCoordinate433 a)).map (traceZeroCoordinateEquiv433 a).symm

theorem traceZeroCoordinateBasis_entry433 (a : I) (ij : TraceZeroCoordinate433 a) :
    traceZeroCoordinateEquiv433 a (traceZeroCoordinateBasis433 (k := k) a ij) = Pi.single ij 1 := by
  rw [traceZeroCoordinateBasis433, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  exact Pi.basisFun_apply _ _ _

theorem traceZeroCoordinateBasis_scalarChange433 (φ : k →+* l) (a : I) (ij : TraceZeroCoordinate433 a) :
    traceZeroMatrixScalarChange433 φ (traceZeroCoordinateBasis433 a ij) = traceZeroCoordinateBasis433 a ij := by
  apply (traceZeroCoordinateEquiv433 a).injective
  funext ab
  rw [traceZeroCoordinateScalarChange433, traceZeroCoordinateBasis_entry433, traceZeroCoordinateBasis_entry433]
  by_cases h : ij = ab
  · subst ab
    simp
  · simp [Pi.single_eq_of_ne (Ne.symm h)]

theorem traceZeroCoordinateExpansion433 (a : I) (X : sl k) :
    (∑ ij, traceZeroCoordinateEquiv433 a X ij • traceZeroCoordinateBasis433 a ij) = X := by
  apply (traceZeroCoordinateEquiv433 a).injective
  rw [map_sum]
  funext ab
  simp only [map_smul, traceZeroCoordinateBasis_entry433, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single ab]
  · simp
  · intro ij _ h
    simp only [Pi.single_eq_of_ne (Ne.symm h), smul_zero]
  · intro h
    exact (h (Finset.mem_univ ab)).elim

#print axioms traceZeroCoordinateEquiv433
#print axioms traceZeroCoordinateScalarChange433
#print axioms traceZeroCoordinateBasis433
#print axioms traceZeroCoordinateBasis_entry433
#print axioms traceZeroCoordinateBasis_scalarChange433
#print axioms traceZeroCoordinateExpansion433

end LiftingAudit
