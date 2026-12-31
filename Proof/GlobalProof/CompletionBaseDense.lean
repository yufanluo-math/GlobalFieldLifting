module

public import Mathlib.Analysis.Normed.Field.Approximation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.Topology.NhdsWithin

@[expose] public section


/-!
# Density of the global algebraic closure in the local algebraic closure

Approximate the minimal polynomial coefficient by coefficient. Continuity
of roots gives the density assertion without any separability assumption.
This is the root approximation argument of Mathlib's Normed.Field.Dense
up to the choice of a nearby root. Here no Krasner step is necessary.
-/
noncomputable section
namespace GlobalProof.FF.CompletionBase
open Polynomial
variable {K F L : Type} [Field K] [NontriviallyNormedField F] [NormedField L]
  [Algebra K F] [Algebra K L] [NormedAlgebra F L] [IsScalarTower K F L]
  [IsAlgClosure F L]
local notation "Ω" => AlgebraicClosure K

theorem closure_dense (hd : DenseRange (algebraMap K F)) (B : Ω →ₐ[K] L) :
    DenseRange B := by
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  apply Metric.denseRange_iff.mpr
  intro a δ hδ
  let f := minpoly F a
  have hint := Algebra.IsIntegral.isIntegral (R:=F) a
  have hf : f.Monic := minpoly.monic hint
  have hn : f.natDegree ≠ 0 := (minpoly.natDegree_pos hint).ne'
  have ha : f.aeval a = 0 := minpoly.aeval F a
  have hε : (δ / (max ‖a‖ 1)) ^ f.natDegree / (f.natDegree + 1) > 0 := by positivity
  obtain ⟨g,gm,gd,gc⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hf hε
  obtain ⟨b,hb,hab⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt
    hε ha hf (gm.map _) ((g.natDegree_map _).trans gd.symm) gc (IsAlgClosed.splits _)
  have close : ‖a - b‖ < δ := by
    rw [← Real.rpow_natCast,← mul_comm_div,div_self,one_mul,
      ← Real.rpow_mul (div_pos hδ (by positivity)).le,mul_inv_cancel₀] at hab
    · simpa [mul_assoc,div_mul_cancel₀ _ (by positivity : (max ‖a‖ 1) > 0).ne'] using hab
    · simp [hn]
    · positivity
  have hr : ((g.map (algebraMap K Ω)).map B.toRingHom).IsRoot b := by
    have eB : B.toRingHom.comp (algebraMap K Ω) = algebraMap K L := RingHom.ext B.commutes
    rw [map_map,eB]
    have h := (mem_aroots.mp hb).2
    rw [aeval_def,← eval_map,map_map,← IsScalarTower.algebraMap_eq K F L] at h
    exact h
  obtain ⟨x,rfl⟩ := (IsAlgClosed.splits _).mem_range_of_isRoot (map_ne_zero gm.ne_zero) hr
  exact ⟨x,by rw [dist_eq_norm]; exact close⟩

theorem agree_of_dense (hd : DenseRange (algebraMap K F)) (B : Ω →ₐ[K] L)
    (isom : ∀ (g : Gal(L/F)) (z : L), ‖g z‖ = ‖z‖)
    {g h : Gal(L/F)} (he : ∀ x, g (B x) = h (B x)) : g = h := by
  have cont (s : Gal(L/F)) : Continuous s := by
    suffices Isometry s from this.continuous
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm,dist_eq_norm,← map_sub,isom]
  exact DFunLike.coe_injective ((closure_dense hd B).equalizer (cont g) (cont h) (funext he))

#print axioms agree_of_dense
end GlobalProof.FF.CompletionBase
end
