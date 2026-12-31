module

public import Mathlib

@[expose] public section


/-! Splitting the middle exactness of the rational coefficient complex. -/

noncomputable section

namespace LiftingAudit

open Matrix

theorem exact_linear_maps_over_field_split_middle {E X Y Z : Type*} [Field E]
    [AddCommGroup X] [Module E X] [AddCommGroup Y] [Module E Y] [AddCommGroup Z] [Module E Z]
    (A : X →ₗ[E] Y) (B : Y →ₗ[E] Z) (h : LinearMap.range A = LinearMap.ker B) :
    ∃ (s : Y →ₗ[E] X) (t : Z →ₗ[E] Y), A.comp s + t.comp B = LinearMap.id := by
  obtain ⟨s₀, hs₀⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨t₀, ht₀⟩ := B.rangeRestrict.exists_rightInverse_of_surjective B.range_rangeRestrict
  obtain ⟨t, ht⟩ := t₀.exists_extend
  have hB (y : Y) : B (t (B y)) = B y := by
    have h₁ := congrArg (fun f : LinearMap.range B →ₗ[E] Y => f (B.rangeRestrict y)) ht
    change t (B y) = t₀ (B.rangeRestrict y) at h₁
    have h₂ := congrArg (fun f : Module.End E (LinearMap.range B) => f (B.rangeRestrict y)) ht₀
    have h₃ := congrArg (fun x : LinearMap.range B => (x : Z)) h₂
    exact (congrArg B h₁).trans h₃
  let p₀ : Y →ₗ[E] Y := LinearMap.id - t.comp B
  have hp (y : Y) : p₀ y ∈ LinearMap.range A := by
    rw [h, LinearMap.mem_ker]
    change B (y - t (B y)) = 0
    rw [map_sub, hB, sub_self]
  let p : Y →ₗ[E] LinearMap.range A := p₀.codRestrict (LinearMap.range A) hp
  refine ⟨s₀.comp p, t, LinearMap.ext fun y => ?_⟩
  have h₄ := congrArg (fun f : Module.End E (LinearMap.range A) => f (p y)) hs₀
  have hs := congrArg (fun x : LinearMap.range A => (x : Y)) h₄
  change A (s₀ (p y)) = y - t (B y) at hs
  change A (s₀ (p y)) + t (B y) = y
  rw [hs, sub_add_cancel]

theorem exact_matrices_over_field_split_middle {E I J K : Type*} [Field E]
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (A : Matrix J I E) (B : Matrix K J E)
    (h : LinearMap.range A.toLin' = LinearMap.ker B.toLin') :
    ∃ (s : Matrix I J E) (t : Matrix J K E), A * s + t * B = 1 := by
  obtain ⟨s, t, ht⟩ := exact_linear_maps_over_field_split_middle A.toLin' B.toLin' h
  refine ⟨LinearMap.toMatrix' s, LinearMap.toMatrix' t, Matrix.toLin'.injective ?_⟩
  simpa only [map_add, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one] using ht

#print axioms exact_matrices_over_field_split_middle

end LiftingAudit
