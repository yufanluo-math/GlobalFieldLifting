module

public import TraceZeroCoefficientExact
public import ElementaryDualRootDetection
public import Mathlib.Topology.Instances.Matrix

@[expose] public section


/-! The actual trace-zero lattice has a coefficient-compatible
coordinate system given by all but one diagonal matrix entry. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]
  (a : ι)

abbrev traceZeroCoordinateIndex := {i : ι × ι // i ≠ (a, a)}

local notation "J" => traceZeroCoordinateIndex a
local notation "T" => principalTraceZero ι R

def integralTraceZeroCoordinates : T →ₗ[R] (J → R) where
  toFun X i := X.val i.val.1 i.val.2
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

private def traceZeroCoordinateFill (x : J → R) : Matrix ι ι R :=
  Matrix.of fun i j => if h : (i, j) = (a, a) then 0 else x ⟨(i, j), h⟩

private def traceZeroCoordinateRebuild (x : J → R) : T :=
  ElementaryDualRootDetection.traceZeroProjection a (traceZeroCoordinateFill a x)

private theorem coordinates_rebuild (x : J → R) :
    integralTraceZeroCoordinates a (traceZeroCoordinateRebuild a x) = x := by
  ext ⟨⟨i, j⟩, hij⟩
  change (traceZeroCoordinateFill a x - Matrix.single a a (traceZeroCoordinateFill a x).trace) i j =
    x ⟨(i, j), hij⟩
  have hs (c : R) : Matrix.single a a c i j = 0 := by
    rw [Matrix.single_apply]
    exact if_neg (by simpa [Prod.mk.injEq, eq_comm] using hij)
  rw [Matrix.sub_apply, hs, sub_zero]
  change (if h : (i, j) = (a, a) then 0 else x ⟨(i, j), h⟩) = _
  rw [dif_neg hij]

private theorem coordinates_injective : Function.Injective (integralTraceZeroCoordinates (R := R) a) := by
  intro X Y he
  have hOff (i j : ι) (h : (i, j) ≠ (a, a)) : X.val i j = Y.val i j :=
    congrFun he ⟨(i, j), h⟩
  have hz : (X.val - Y.val).trace = 0 := by
    rw [Matrix.trace_sub, show X.val.trace = 0 from X.prop, show Y.val.trace = 0 from Y.prop, sub_zero]
  have htr : (X.val - Y.val).trace = X.val a a - Y.val a a := by
    unfold Matrix.trace
    rw [Finset.sum_eq_single a]
    · rfl
    · intro j _ hj
      have h := hOff j j (by simpa [Prod.mk.injEq] using hj)
      rw [Matrix.diag_apply, Matrix.sub_apply, h, sub_self]
    · simp
  have hAnchor : X.val a a = Y.val a a := sub_eq_zero.mp (htr.symm.trans hz)
  apply Subtype.ext
  ext i j
  by_cases h : (i, j) = (a, a)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    exact hAnchor
  · exact hOff i j h

def integralTraceZeroCoordinateEquiv : T ≃ₗ[R] (J → R) :=
  LinearEquiv.ofBijective (integralTraceZeroCoordinates a)
    ⟨coordinates_injective a, fun x => ⟨traceZeroCoordinateRebuild a x, coordinates_rebuild a x⟩⟩

theorem integralTraceZeroCoordinateEquiv_inverse (x : J → R) :
    (integralTraceZeroCoordinateEquiv a).symm x = traceZeroCoordinateRebuild a x := by
  apply (integralTraceZeroCoordinateEquiv a).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (coordinates_rebuild a x).symm

theorem integralTraceZeroCoordinates_map (f : R →+* S) (X : T) (j : J) :
    integralTraceZeroCoordinateEquiv (R := S) a (traceZeroMap f X) j =
      f (integralTraceZeroCoordinateEquiv a X j) := rfl

variable [TopologicalSpace R] [IsTopologicalRing R]

omit [IsTopologicalRing R] in
theorem integralTraceZeroCoordinateEquiv_continuous :
    Continuous (integralTraceZeroCoordinateEquiv (R := R) a) := by
  apply continuous_pi
  intro j
  exact continuous_subtype_val.matrix_elem _ _

theorem integralTraceZeroCoordinateEquiv_inverse_continuous :
    Continuous (integralTraceZeroCoordinateEquiv (R := R) a).symm := by
  have hfill : Continuous (traceZeroCoordinateFill (R := R) a) := by
    apply continuous_matrix
    intro i j
    change Continuous fun x : J → R => if h : (i, j) = (a, a) then 0 else x ⟨(i, j), h⟩
    by_cases h : (i, j) = (a, a)
    · simpa only [dif_pos h] using
        (continuous_const : Continuous (fun _ : J → R => (0 : R)))
    · simpa only [dif_neg h] using
        (continuous_apply (⟨(i, j), h⟩ : J) : Continuous (fun x : J → R => x ⟨(i, j), h⟩))
  have hproj : Continuous (ElementaryDualRootDetection.traceZeroProjection (R := R) a) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun X : Matrix ι ι R => X - Matrix.single a a X.trace)
    apply continuous_id.sub
    apply continuous_matrix
    intro i j
    by_cases h : (i, j) = (a, a)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simpa [Matrix.trace, Matrix.diag] using
        (continuous_finsetSum Finset.univ (fun k _ => continuous_id.matrix_elem k k) :
          Continuous (fun X : Matrix ι ι R => ∑ k : ι, X k k))
    · have hs (X : Matrix ι ι R) : Matrix.single a a X.trace i j = 0 := by
        rw [Matrix.single_apply]
        exact if_neg (by simpa [Prod.mk.injEq, eq_comm] using h)
      simpa only [hs] using
        (continuous_const : Continuous (fun _ : Matrix ι ι R => (0 : R)))
  exact (hproj.comp hfill).congr (fun x => (integralTraceZeroCoordinateEquiv_inverse a x).symm)

#print axioms integralTraceZeroCoordinateEquiv
#print axioms integralTraceZeroCoordinates_map
#print axioms integralTraceZeroCoordinateEquiv_inverse_continuous

end LiftingAudit
