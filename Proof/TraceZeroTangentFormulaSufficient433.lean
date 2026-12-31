module

public import TraceZeroScalarBracketCentralizer433
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section


/-! A square-zero matrix itself lies in its commutator image. This
proves the sufficiency of the bracket-plus-scalar tangency formula. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "Q" => Mat ⧸ traceZeroScalarLine k I

theorem matrix_square_zero_self_bracket433 (N : Mat) (hN : N * N = 0) :
    ∃ B : Mat, N * B - B * N = N := by
  let n : Module.End k (I → k) := Matrix.toLin' N
  obtain ⟨W, hW⟩ := (LinearMap.ker n).exists_isCompl
  let p := W.projection (LinearMap.ker n) hW.symm
  have hn (x : I → k) : n (n x) = 0 := by
    have h := congrArg (fun A : Mat => Matrix.toLin' A x) hN
    simpa only [Matrix.toLin'_mul_apply, map_zero, LinearMap.zero_apply] using h
  have hpn (x : I → k) : p (n x) = 0 := by
    apply LinearMap.mem_ker.mp
    change n x ∈ (W.projection (LinearMap.ker n) hW.symm).ker
    rw [Submodule.ker_projection]
    exact LinearMap.mem_ker.mpr (hn x)
  have hnp (x : I → k) : n (p x) = n x := by
    have hr : n ((LinearMap.ker n).projection W hW x) = 0 :=
      LinearMap.mem_ker.mp (Submodule.projection_apply_mem hW x)
    have h := congrArg n (Submodule.projection_add_projection_eq_self hW.symm x)
    simpa only [map_add, hr, add_zero] using h
  let B := p.toMatrix'
  have hB : B.toLin' = p := Matrix.toLin'_toMatrix' p
  refine ⟨B, Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro x
  simp only [map_sub, LinearMap.sub_apply, Matrix.toLin'_mul_apply, hB]
  change n (p x) - p (n x) = n x
  rw [hnp, hpn, sub_zero]

theorem traceZeroTangentFormulaSufficient433 (N A : Mat) (hN : N * N = 0) (c : k) :
    ((Submodule.Quotient.mk (N * A - A * N + c • N)) : Q) ∈
      (traceZeroScalarQuotientBracket N).range := by
  obtain ⟨B, hB⟩ := matrix_square_zero_self_bracket433 N hN
  let q := (traceZeroScalarLine k I).mkQ
  refine ⟨q (A + c • B), ?_⟩
  change q (N * (A + c • B) - (A + c • B) * N) = q (N * A - A * N + c • N)
  rw [mul_add, add_mul, add_sub_add_comm, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hB]

#print axioms matrix_square_zero_self_bracket433
#print axioms traceZeroTangentFormulaSufficient433

end LiftingAudit
