module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section


noncomputable section
set_option maxHeartbeats 3700000

namespace LiftingCharZero.CHT

open scoped BigOperators DirectSum

variable {R A V W : Type*} [Ring R]
variable [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
variable (M : A → Submodule R V)

/-- The canonical isotypic submodule of a prescribed simple model, as the
sum of images of all linear maps over the acting ring. -/
def simpleTypeHomSpan (R V W : Type*) [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] : Submodule R V :=
  ⨆ f : W →ₗ[R] V, LinearMap.range f

/-- For an actual finite independent spanning family of simple modules,
the canonical isotypic submodule is exactly the sum of the original
summands of that simple type. The construction applies to the actual
group-algebra module supplied by Maschke. -/
theorem simpleTypeHomSpan_eq_isotypic_summands [Fintype A] [IsSimpleModule R W]
    (hS : ∀ a, IsSimpleModule R (M a)) (hDirect : iSupIndep M) (hTop : (⨆ a, M a) = ⊤) :
    simpleTypeHomSpan R V W = ⨆ a : A, ⨆ (_ : Nonempty (W ≃ₗ[R] M a)), M a := by
  classical
  let N := ⨆ a : A, ⨆ (_ : Nonempty (W ≃ₗ[R] M a)), M a
  change simpleTypeHomSpan R V W = N
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap M)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hDirect hTop)
  let c (a : A) : V →ₗ[R] M a := (DirectSum.component R A (fun l => ↥(M l)) a).comp e.symm.toLinearMap
  have he (x : V) : (∑ a, ((c a x : M a) : V)) = x := by
    calc
      _ = e (∑ a, DirectSum.of (fun l => ↥(M l)) a (c a x)) := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro a _
        change ((c a x : M a) : V) =
          DirectSum.coeLinearMap M (DirectSum.of (fun l => ↥(M l)) a (c a x))
        rw [DirectSum.coeLinearMap_of]
      _ = e (e.symm x) := by
        congr 1
        exact DirectSum.sum_univ_of (e.symm x)
      _ = x := e.apply_symm_apply x
  apply le_antisymm
  · apply iSup_le
    intro f
    rintro _ ⟨x, rfl⟩
    rw [← he (f x)]
    apply Submodule.sum_mem N
    intro a _
    by_cases ha : Nonempty (W ≃ₗ[R] M a)
    · exact (le_iSup₂ (f := fun i (_ : Nonempty (W ≃ₗ[R] M i)) => M i) a ha) (c a (f x)).2
    · let : IsSimpleModule R (M a) := hS a
      have hn : (c a).comp f = 0 := by
        by_contra h
        exact ha ⟨LinearEquiv.ofBijective ((c a).comp f) (LinearMap.bijective_of_ne_zero h)⟩
      have hh := DFunLike.congr_fun hn x
      change c a (f x) = 0 at hh
      rw [hh]
      exact N.zero_mem
  · apply iSup_le
    intro a
    apply iSup_le
    rintro ⟨e'⟩ x hx
    let f := (M a).subtype.comp e'.toLinearMap
    exact Submodule.mem_iSup_of_mem f ⟨e'.symm ⟨x, hx⟩, congrArg Subtype.val (e'.apply_symm_apply ⟨x, hx⟩)⟩

#print axioms simpleTypeHomSpan_eq_isotypic_summands

end LiftingCharZero.CHT
