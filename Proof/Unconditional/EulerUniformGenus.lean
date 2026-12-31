module

public import Unconditional.EulerSpan

@[expose] public section


/-!
# Uniformity in constant extensions

Starting with a basis of L over F(t), choose a basis of kL over k(t)
among its images. Each image has pole degree bounded by the pole
degree before extension. The bound follows from the formula for the
degree of the polar divisor applied to each nonconstant basis vector.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 190000
set_option Elab.async false

variable {F L k K : Type} [Field F] [Field L] [Field k] [Field K] [Algebra F L]
  [Algebra F K] [Algebra k K] [Algebra F k] [IsScalarTower F k K]
  [IsFunctionField F L] [IsFunctionField k K]

theorem pole_compositum (f : L →ₐ[F] K) (hg : IntermediateField.adjoin k (Set.range f) = ⊤)
    (u : L) :
    deg (poleDivisor (f u) : Divisor k K) ≤ deg (poleDivisor u : Divisor F L) := by
  by_cases h : IsAlgebraic k (f u)
  · have he : (poleDivisor (f u) : Divisor k K) = 0 := by
      ext v
      by_cases hn : f u = 0
      · simp [hn]
      · simp [v.ord_eq_zero_of_isAlgebraic h hn]
    rw [he,map_zero]
    exact deg_nonneg (poleDivisor_nonneg u)
  have hu : Transcendental F u := fun hi =>
    h ((hi.algHom f).extendScalars (algebraMap F k).injective)
  haveI := finiteDimensional_adjoin hu
  rw [deg_poleDivisor (show Transcendental k (f u) from h),deg_poleDivisor hu]
  exact_mod_cast compositum_rank f hg u

variable (F L) in
theorem genus_uniform :
    ∃ g : ℕ, ∀ (k K : Type) [Field k] [Field K] [Algebra F K] [Algebra k K]
      [Algebra F k] [IsScalarTower F k K] [Algebra.IsAlgebraic F k] [IsFunctionField k K]
      (f : L →ₐ[F] K), IntermediateField.adjoin k (Set.range f) = ⊤ → genusInt k K ≤ g := by
  classical
  obtain ⟨x,hx,hfin⟩ := IsFunctionField.exists_transcendental_finiteDimensional (k:=F) (K:=L)
  let D := IntermediateField.adjoin F {x}
  let b := finBasis D L
  let w (i : Fin (finrank D L)) := deg (poleDivisor (b i) : Divisor F L)
  let H := ∑ i, w i
  have hw (i) : w i ≤ H := Finset.single_le_sum (f:=w)
    (fun j _ => deg_nonneg (poleDivisor_nonneg _)) (Finset.mem_univ i)
  refine ⟨finrank D L * H.toNat,?_⟩
  intro k K _ _ _ _ _ _ _ _ f hg
  have hfx : Transcendental F (f x) := fun h => hx ((isAlgebraic_algHom_iff f f.injective).mp h)
  have htx : Transcendental k (f x) := hfx.extendScalars k
  let U := IntermediateField.adjoin k {f x}
  haveI : FiniteDimensional U K := finiteDimensional_adjoin htx
  have hs : Submodule.span U (Set.range (f ∘ b)) = ⊤ := compositum_span f hg x b
  have he := Submodule.exists_fun_fin_finrank_span_eq U (Set.range (f ∘ b))
  rw [hs,finrank_top] at he
  obtain ⟨v,hv,hs',hi⟩ := he
  let c : Basis (Fin (finrank U K)) U K := Basis.mk hi hs'.ge
  have hh (i) : deg (poleDivisor (c i) : Divisor k K) ≤ (H.toNat : ℤ) := by
    obtain ⟨j,hj⟩ := hv i
    have hvj : c i = f (b j) := by
      unfold c
      rw [Basis.mk_apply]
      exact hj.symm
    rw [hvj]
    exact (pole_compositum f hg (b j)).trans ((hw j).trans (Int.self_le_toNat H))
  apply (genus_basis htx c).trans
  calc
    _ ≤ ∑ _ : Fin (finrank U K), (H.toNat : ℤ) := Finset.sum_le_sum (fun i _ => hh i)
    _ = ((finrank U K * H.toNat : ℕ) : ℤ) := by simp
    _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right H.toNat (compositum_rank f hg x)

#print axioms genus_uniform
end GlobalProof.FF.EulerGrowth
end
