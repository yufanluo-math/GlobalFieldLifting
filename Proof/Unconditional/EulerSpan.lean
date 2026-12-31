module

public import Unconditional.EulerGenus

@[expose] public section


/-!
# Linear spanning under extension of the field of constants

The images of a basis over F(t) span over k(t) in a compositum. The
argument uses only that a finite-dimensional invariant space is stable
under the inverse of every nonzero multiplication preserving it.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

variable {F L k K : Type} [Field F] [Field L] [Field k] [Field K] [Algebra F L]
  [Algebra F K] [Algebra k K]

theorem span_compositum {U : IntermediateField k K} (f : L →ₐ[F] K)
    (hg : IntermediateField.adjoin k (Set.range f) = ⊤)
    {I : Type} [Fintype I] (b : I → L)
    (h : ∀ z, f z ∈ Submodule.span U (Set.range (f ∘ b))) :
    Submodule.span U (Set.range (f ∘ b)) = ⊤ := by
  let V := Submodule.span U (Set.range (f ∘ b))
  haveI : FiniteDimensional U V := FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have hv : (1 : K) ∈ V := by simpa using h 1
  let P (x : K) := ∀ y, y ∈ V → x*y ∈ V
  have hm (z : L) : P (f z) := by
    intro y hy
    refine Submodule.span_induction (p:=fun y _ => f z * y ∈ V) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i,rfl⟩
      simpa [Function.comp_apply] using h (z*b i)
    · rw [mul_zero]; exact V.zero_mem
    · intro x y _ _ hx hy
      rw [mul_add]; exact V.add_mem hx hy
    · intro a x _ hx
      rw [mul_smul_comm]; exact V.smul_mem a hx
  have hinv (x : K) (hx : P x) : P x⁻¹ := by
    intro y hy
    by_cases hx0 : x = 0
    · rw [hx0,inv_zero,zero_mul]; exact V.zero_mem
    let l : V →ₗ[U] V := (LinearMap.mulLeft U x).restrict hx
    have hli : Function.Injective l := by
      intro a b e
      exact Subtype.ext (mul_left_cancel₀ hx0 (congrArg Subtype.val e))
    obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective.mp hli) ⟨y,hy⟩
    have he : x*z.val = y := congrArg Subtype.val hz
    rw [← he,inv_mul_cancel_left₀ hx0]
    exact z.property
  have hp (x : K) (hx : x ∈ IntermediateField.adjoin k (Set.range f)) : P x := by
    refine IntermediateField.adjoin_induction k (p:=fun x _ => P x) ?_ ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨z,rfl⟩; exact hm z
    · intro c y hy
      rw [IsScalarTower.algebraMap_apply k U K c,← Algebra.smul_def]
      exact V.smul_mem (algebraMap k U c) hy
    · intro a b _ _ ha hb y hy
      rw [add_mul]; exact V.add_mem (ha y hy) (hb y hy)
    · intro z _ hz; exact hinv z hz
    · intro a b _ _ ha hb y hy
      rw [mul_assoc]; exact ha _ (hb _ hy)
  rw [eq_top_iff]
  intro x _
  simpa using hp x (by rw [hg]; trivial) 1 hv

variable [Algebra F k] [IsScalarTower F k K]

theorem compositum_span (f : L →ₐ[F] K) (hg : IntermediateField.adjoin k (Set.range f) = ⊤)
    (x : L) {I : Type} [Fintype I] (b : Basis I (IntermediateField.adjoin F {x}) L) :
    Submodule.span (IntermediateField.adjoin k {f x}) (Set.range (f ∘ b)) = ⊤ := by
  let D := IntermediateField.adjoin F {x}
  let U := IntermediateField.adjoin k {f x}
  have he : D ≤ (U.restrictScalars F).comap f := by
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.singleton_subset_iff]
    exact IntermediateField.mem_adjoin_simple_self k (f x)
  apply span_compositum f hg b
  intro z
  rw [← b.sum_repr z,map_sum]
  apply Submodule.sum_mem
  intro i _
  let a := b.repr z i
  let u : U := ⟨f a.val, he a.property⟩
  have hmem : f (b i) ∈ Submodule.span U (Set.range (f ∘ b)) :=
    Submodule.subset_span (Set.mem_range_self i)
  have h' := (Submodule.span U (Set.range (f ∘ b))).smul_mem u hmem
  rw [Algebra.smul_def] at h' ⊢
  rw [map_mul]
  exact h'

theorem compositum_rank (f : L →ₐ[F] K) (hg : IntermediateField.adjoin k (Set.range f) = ⊤)
    (x : L) [FiniteDimensional (IntermediateField.adjoin F {x}) L] :
    finrank (IntermediateField.adjoin k {f x}) K ≤ finrank (IntermediateField.adjoin F {x}) L := by
  let D := IntermediateField.adjoin F {x}
  let U := IntermediateField.adjoin k {f x}
  let b := finBasis D L
  have hr : finrank U (Submodule.span U (Set.range (f ∘ b))) ≤ Fintype.card (Fin (finrank D L)) :=
    finrank_range_le_card (R:=U) (f ∘ b)
  rw [compositum_span f hg x b,finrank_top,Fintype.card_fin] at hr
  exact hr

#print axioms compositum_rank
end GlobalProof.FF.EulerGrowth
end
