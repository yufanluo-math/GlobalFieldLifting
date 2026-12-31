module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.Topology.NhdsWithin

@[expose] public section


/-!
# Polynomial relations after completing the base field

For an automorphism preserving the valuation ring, polynomial relations
persist over the completion. If a relation failed at the image, choose
an intermediate nonzero size from the dense base field. The strict
inequalities on the two evaluations survive approximation of the
coefficients. This contradicts preservation of the valuation ring after
dividing by the chosen scalar.
-/
noncomputable section
namespace GlobalProof.FF.CompletionBase
open Polynomial
variable {K F L : Type} [Field K] [NontriviallyNormedField F] [NormedField L]
  [Algebra K F] [Algebra K L] [NormedAlgebra F L] [IsScalarTower K F L]
local notation "Ω" => AlgebraicClosure K

private theorem small_ground (hd : DenseRange (algebraMap K F)) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : K, 0 < ‖algebraMap K L u‖ ∧ ‖algebraMap K L u‖ < ε := by
  obtain ⟨b,hb,he⟩ := NormedField.exists_norm_lt F hε
  have ho : IsOpen {x : F | 0 < ‖x‖ ∧ ‖x‖ < ε} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  obtain ⟨u,hu⟩ := hd.mem_nhds (ho.mem_nhds (show b ∈ _ from ⟨hb,he⟩))
  refine ⟨u,?_⟩
  rw [IsScalarTower.algebraMap_apply K F L, norm_algebraMap,norm_one,mul_one]
  exact hu

theorem transfer_zero (hd : DenseRange (algebraMap K F)) (B : Ω →ₐ[K] L)
    (d : Gal(AlgebraicClosure K/K)) (stable : ∀ x, ‖B (d x)‖ ≤ 1 ↔ ‖B x‖ ≤ 1)
    (x : Ω) (P : F[X]) (hp : aeval (B x) P = 0) : aeval (B (d x)) P = 0 := by
  by_contra h
  let t (y : Ω) (c : ℕ → F) :=
    ∑ i ∈ Finset.range (P.natDegree+1), algebraMap F L (c i) * B y ^ i
  have ca : Continuous (algebraMap F L) := by
    suffices Isometry (algebraMap F L) from this.continuous
    apply Isometry.of_dist_eq
    intro a b
    rw [dist_eq_norm,dist_eq_norm,← map_sub,norm_algebraMap,norm_one,mul_one]
  have tc (y : Ω) : Continuous (t y) := by
    exact continuous_finsetSum _ (fun i _ =>
      (ca.comp (continuous_apply i)).mul continuous_const)
  have et (y : Ω) : t y P.coeff = aeval (B y) P := by
    rw [aeval_eq_sum_range]
    simp only [t,Algebra.smul_def]
  obtain ⟨u,hu,ub⟩ := small_ground (L:=L) hd (norm_pos_iff.mpr h)
  let δ := ‖algebraMap K L u‖
  have openU : IsOpen {c : ℕ → F | ‖t x c‖ < δ ∧ δ < ‖t (d x) c‖} :=
    (isOpen_lt (tc x).norm continuous_const).inter (isOpen_lt continuous_const (tc (d x)).norm)
  have mem : (fun i => P.coeff i) ∈ {c : ℕ → F | ‖t x c‖ < δ ∧ δ < ‖t (d x) c‖} := by
    change ‖t x P.coeff‖ < δ ∧ δ < ‖t (d x) P.coeff‖
    rw [et,et,hp,norm_zero]
    exact ⟨hu,ub⟩
  have dense : DenseRange (fun c : ℕ → K => fun i => algebraMap K F (c i)) :=
    DenseRange.piMap (X:=fun _ : ℕ => K) (Y:=fun _ => F)
      (f:=fun _ => algebraMap K F) (fun _ => hd)
  obtain ⟨c,hc⟩ := dense.mem_nhds (openU.mem_nhds mem)
  let z := ∑ i ∈ Finset.range (P.natDegree+1), algebraMap K Ω (c i) * x^i
  have e (g : Gal(AlgebraicClosure K/K)) :
      B (g z) = t (g x) (fun i => algebraMap K F (c i)) := by
    simp only [z,t,map_sum,map_mul,map_pow,AlgEquiv.commutes,AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply K F L]
  have small : ‖B z‖ < δ := by
    rw [show B z = t x (fun i => algebraMap K F (c i)) from e 1]
    exact hc.1
  have big : δ < ‖B (d z)‖ := by rw [e]; exact hc.2
  have cmp := stable (z / algebraMap K Ω u)
  rw [map_div₀,d.commutes,map_div₀,map_div₀,B.commutes,norm_div,norm_div,
    div_le_one hu,div_le_one hu] at cmp
  exact big.not_ge (cmp.mpr small.le)

#print axioms transfer_zero
end GlobalProof.FF.CompletionBase
end
