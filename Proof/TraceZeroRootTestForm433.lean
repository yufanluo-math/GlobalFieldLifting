module

public import TraceZeroPrimePairing433
public import TraceZeroPrimeFieldRootTangency433
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Tactic.Abel

@[expose] public section


/-! The original root test on a prime-field bilinear form gives the
bracket and trace formulas using the checked root-tangency proposition. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option maxHeartbeats 950000

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "B[" X "," Y "]" => (X * Y - Y * X)

omit [DecidableEq I] in
theorem traceZeroBracketForm_trace433 (X Y A : Mat) (c : k) :
    (Y * (B[X, A] + c • X)).trace =
      (B[X, Y] * (-A)).trace + c * (X * Y).trace := by
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg,
    Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul,
    smul_eq_mul, ← mul_assoc]
  rw [Matrix.trace_mul_cycle Y A X, Matrix.trace_mul_comm Y X]
  abel

variable [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "Tr" => Algebra.trace P k

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra
local instance : Module P sl := Module.restrictScalars P k sl

def traceZeroFormDual433 (i₀ : I) (β : sl →+ sl →+ P) : sl →+ Q :=
  (traceZeroPrimePairing433 p i₀).symm.toAddMonoidHom.comp
  { toFun := fun X => (β X).toZModLinearMap p
    map_zero' := by ext Y; exact DFunLike.congr_fun (map_zero β) Y
    map_add' := fun X Y => by ext Z; exact DFunLike.congr_fun (map_add β X Y) Z }

theorem traceZeroFormDual_eval433 (i₀ : I) (β : sl →+ sl →+ P) (X Y : sl) :
    traceZeroPrimePairing433 p i₀ (traceZeroFormDual433 p i₀ β X) Y = β X Y := by
  change traceZeroPrimePairing433 p i₀
    ((traceZeroPrimePairing433 p i₀).symm ((β X).toZModLinearMap p)) Y = β X Y
  rw [AddEquiv.apply_symm_apply]
  rfl

theorem traceZeroRootTestForm_formula433 (n : ℕ) (i₀ : Fin n)
    (h : (Odd p ∧ 2 ≤ n ∧ 5 ≤ Fintype.card k) ∨ (p = 2 ∧ 3 ≤ n ∧ 8 ≤ Fintype.card k))
    (β : (LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)) →+
      (LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)) →+ P)
    (hVan : ∀ X Y : LinearMap.ker (Matrix.traceLinearMap (Fin n) k k),
      X.1 ∈ traceZeroMatrixRoots (Fin n) k → Y.1 * X.1 = X.1 * Y.1 → β X Y = 0) :
    ∃ (A : Matrix (Fin n) (Fin n) k) (c : k),
      ∀ X Y : LinearMap.ker (Matrix.traceLinearMap (Fin n) k k),
        β X Y = Tr ((B[X.1, Y.1] * A).trace) + Tr (c * (X.1 * Y.1).trace) := by
  let u := RestrictScalars.addEquiv P k (LinearMap.ker (Matrix.traceLinearMap (Fin n) k k))
  let v := RestrictScalars.addEquiv P k (Matrix (Fin n) (Fin n) k ⧸ traceZeroScalarLine k (Fin n))
  let f := traceZeroFormDual433 p i₀ β
  let domainModule :=
    RestrictScalars.module P k (LinearMap.ker (Matrix.traceLinearMap (Fin n) k k))
  let rangeModule :=
    RestrictScalars.module P k (Matrix (Fin n) (Fin n) k ⧸ traceZeroScalarLine k (Fin n))
  let g : RestrictScalars P k (LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)) →+
      RestrictScalars P k (Matrix (Fin n) (Fin n) k ⧸ traceZeroScalarLine k (Fin n)) :=
    v.symm.toAddMonoidHom.comp (f.comp u.toAddMonoidHom)
  let T := @AddMonoidHom.toZModLinearMap p _ _ _ _ domainModule rangeModule g
  have hT (X : RestrictScalars P k (LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)))
      (hX : (u X).1 ∈ traceZeroMatrixRoots (Fin n) k) :
      v (T.toFun X) ∈ (traceZeroScalarQuotientBracket (u X).1).range := by
    change v (v.symm (f (u X))) ∈ _
    rw [AddEquiv.apply_symm_apply]
    apply (traceZeroPrimePairing_tangent_iff433 p i₀ (u X) (f (u X))).mpr
    intro Y hY
    rw [traceZeroFormDual_eval433]
    exact hVan (u X) Y hX hY
  obtain ⟨A, c, hA⟩ := (traceZeroPrimeFieldRootTangency433 p n h T).mp hT
  refine ⟨-A, c, ?_⟩
  intro X Y
  have hn := hA (u.symm X)
  change v (v.symm (f (u (u.symm X)))) = Submodule.Quotient.mk
    (B[(u (u.symm X)).1, A] + c • (u (u.symm X)).1) at hn
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at hn
  have hpair := congrArg (fun W => traceZeroPrimePairing433 p i₀ W Y) hn
  rw [traceZeroFormDual_eval433, traceZeroPrimePairing_mk433, traceZeroBracketForm_trace433,
    map_add] at hpair
  exact hpair

#print axioms traceZeroBracketForm_trace433
#print axioms traceZeroRootTestForm_formula433

end LiftingAudit
