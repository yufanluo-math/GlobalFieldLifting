module

public import BufferedSaturatedLocalMatrixValues433
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-! Equation (uniform-z-exact) with saturation only inside continuous
cochains. Division by a nonzero scalar is continuous on its image. -/
noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
variable {O I H : Type} [CommRing O] [IsDomain O] [Fintype I] [DecidableEq I]
  [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O] [TopologicalSpace H]
local notation "T" => principalTraceZero I O

omit [DecidableEq I] in
theorem localTraceZero_continuous_of_smul433 (u : O) (hu : u ≠ 0) (f : H → T)
    (h : Continuous (u • f)) : Continuous f := by
  have emb := (show Continuous (fun x : O => u*x) from continuous_const.mul continuous_id).isClosedEmbedding
    (fun x y hxy => mul_left_cancel₀ hu hxy)
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply emb.isEmbedding.continuous_iff.mpr
  have val : Continuous (fun g : H => ((u • f) g).val) :=
    (show Continuous (fun v : T => (v.val : Matrix I I O)) from continuous_subtype_val).comp h
  have row : Continuous (fun g : H => ((u • f) g).val i) := (continuous_apply i).comp val
  exact (continuous_apply j).comp row

theorem localContinuousMatrixLattice_exact433 (π : O) (hπ : π ≠ 0) (a b : ℕ)
    (Z : Submodule O (H → T)) (isCochain : ∀ z ∈ Z, Continuous z)
    (sat : ∀ f : H → T, Continuous f → π^a • f ∈ Z → f ∈ Z) :
    let shift := fun (f : H → principalTraceZero I (PrincipalAdicQuotient π b)) g =>
      principalTraceZeroShift π a b (f g)
    let drop := fun (f : H → principalTraceZero I (PrincipalAdicQuotient π (a+b))) g =>
      traceZeroMap (principalAdicReduce π (Nat.le_add_right a b)) (f g)
    Function.Injective shift ∧ shift '' localMatrixLatticeValues433 π Z b ⊆ localMatrixLatticeValues433 π Z (a+b) ∧
    drop '' localMatrixLatticeValues433 π Z (a+b) = localMatrixLatticeValues433 π Z a ∧
    ∀ f ∈ localMatrixLatticeValues433 π Z (a+b), drop f = 0 ↔ ∃ g ∈ localMatrixLatticeValues433 π Z b, shift g = f :=
  localMatrixLattice_exact433 π Z a b hπ (fun f hf => sat f
    (localTraceZero_continuous_of_smul433 (π^a) (pow_ne_zero _ hπ) f (isCochain _ hf)) hf)

#print axioms localTraceZero_continuous_of_smul433
#print axioms localContinuousMatrixLattice_exact433
end LiftingAudit
end
