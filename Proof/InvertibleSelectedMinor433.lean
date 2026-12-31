module

public import Mathlib

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

set_option maxHeartbeats 2700000

variable {K c u : Type*} [NontriviallyNormedField K] [CompleteSpace K]
variable [Fintype c] [Fintype u]

/-- Projection to the columns complementary to the chosen minor. -/
def formalFreeCoordinates433 : ((c ⊕ u) → K) →ₗ[K] (u → K) :=
  LinearMap.pi fun j => LinearMap.proj (Sum.inr j)

/-- A square nonsingular active block makes the full derivative together
with projection to the remaining coordinates an isomorphism. -/
theorem joint_derivative_equiv_of_selected_minor [DecidableEq c]
    (D : ((c ⊕ u) → K) →ₗ[K] (c → K)) (J : Matrix c c K)
    (hJ : J.det ≠ 0) (hD : ∀ x, D (Sum.elim x 0) = J.mulVec x) :
    ∃ T : ((c ⊕ u) → K) ≃L[K] ((c → K) × (u → K)),
      ∀ x, T x = (D x, formalFreeCoordinates433 x) := by
  let F : ((c ⊕ u) → K) →ₗ[K] (u → K) := formalFreeCoordinates433
  let L := D.prod F
  have hunit : IsUnit J := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hJ
  let M := J.toLinearEquiv' (hunit.nonempty_invertible.some)
  have hM (x : c → K) : D (Sum.elim x 0) = M x := hD x
  have hsplit (x : (c ⊕ u) → K) :
      Sum.elim (x ∘ Sum.inl) (0 : u → K) + Sum.elim (0 : c → K) (F x) = x := by
    funext i
    cases i <;> simp [F, formalFreeCoordinates433]
  have hL : Function.Bijective L := by
    constructor
    · intro x y he
      have hfree : F x = F y := congrArg Prod.snd he
      have hact : D x = D y := congrArg Prod.fst he
      have hact' : M (x ∘ Sum.inl) = M (y ∘ Sum.inl) := by
        rw [← hsplit x, ← hsplit y, map_add, map_add, hM, hM, hfree] at hact
        exact add_right_cancel hact
      calc
        x = _ := (hsplit x).symm
        _ = _ := by rw [M.injective hact', hfree]
        _ = y := hsplit y
    · rintro ⟨x, y⟩
      let t := M.symm (x - D (Sum.elim 0 y))
      let z : (c ⊕ u) → K := Sum.elim t y
      have hz : z = Sum.elim t (0 : u → K) + Sum.elim (0 : c → K) y := by
        funext i
        cases i <;> simp [z]
      refine ⟨z, Prod.ext ?_ ?_⟩
      · change D z = x
        rw [hz, map_add, hM, show t = M.symm (x - D (Sum.elim 0 y)) from rfl, M.apply_symm_apply,
          sub_add_cancel]
      · change F z = y
        funext j
        exact rfl
  exact ⟨(LinearEquiv.ofBijective L hL).toContinuousLinearEquiv, fun x => rfl⟩

/-- The vector of indices left free after selecting a nonsingular minor
has the cardinality of the ambient coordinates minus the equations. -/
theorem selected_minor_free_coordinate_dimension :
    Fintype.card (c ⊕ u) - Fintype.card c = Fintype.card u := by
  rw [Fintype.card_sum, Nat.add_sub_cancel_left]

#print axioms joint_derivative_equiv_of_selected_minor
#print axioms selected_minor_free_coordinate_dimension

end LiftingCharZero.PadicFixedDeterminant
