module
public import Mathlib.Data.Fintype.BigOperators

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The finite character argument in the correction step

We use ℚ/ℤ as target, viewing p-primary pairings there. Perfection and
transposition are the stated arithmetic duality inputs. The passage to
the annihilator of a family of local conditions is proved below.
-/

noncomputable section
namespace NewProof.Selmer
abbrev RationalCircle := AddCircle (1 : ℚ)

variable {R H B M : Type*} [CommRing R] [AddCommGroup H] [Module R H]
  [AddCommGroup B] [AddCommGroup M] [Module R M]

/-- An element outside the image is detected by a character of the
quotient. Only surjectivity of the second variable of the pairing is needed. -/
theorem range_of_annihilator (f : M →ₗ[R] H)
    (pair : H →+ B →+ RationalCircle)
    (perfect : Function.Surjective pair.flip) (x : H)
    (orth : ∀ y, (∀ z, pair (f z) y = 0) → pair x y = 0) :
    x ∈ f.range := by
  by_contra hn
  have ne : f.range.mkQ x ≠ 0 := fun h => hn (Submodule.Quotient.mk_eq_zero _ |>.mp h)
  obtain ⟨χ, det⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ne
  let ψ : H →+ RationalCircle := (χ : (H ⧸ f.range) →+ RationalCircle).comp f.range.mkQ.toAddMonoidHom
  obtain ⟨y, hy⟩ := perfect ψ
  have eq (h : H) : pair h y = χ (f.range.mkQ h) := DFunLike.congr_fun hy h
  apply det
  rw [← eq]
  apply orth
  intro z
  rw [eq, show f.range.mkQ (f z) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, rfl⟩,
    map_zero]

variable {V : Type*} [Fintype V] {Z : V → Type*}
    [∀ v, AddCommGroup (Z v)] [∀ v, Module R (Z v)]

/-- Testing the boundary on one supported tuple at a time recovers all
the local tests. The transpose may have either sign. -/
theorem local_range_of_annihilator
    (f : (∀ v, Z v) →ₗ[R] H)
    (pair : H →+ B →+ RationalCircle)
    (perfect : Function.Surjective pair.flip)
    (test : ∀ v, Z v →+ B →+ RationalCircle)
    (transpose : ∀ z y, pair (f z) y = 0 ↔ ∑ v, test v (z v) y = 0)
    (x : H) (orth : ∀ y, (∀ v z, test v z y = 0) → pair x y = 0) :
    x ∈ f.range := by
  classical
  refine range_of_annihilator f pair perfect x ?_
  intro y hy
  apply orth y
  intro v z
  have sum := (transpose (Pi.single v z) y).mp (hy _)
  rw [Fintype.sum_eq_single v, Pi.single_eq_same] at sum
  · exact sum
  · intro w hw
    rw [Pi.single_eq_of_ne hw, map_zero, AddMonoidHom.zero_apply]

/-- In the global reciprocity sum, the old primal and fresh dual tests
are orthogonal away from the selected prime. -/
theorem reciprocity_at_one {Q : Type*} [AddCommGroup Q] (e : V → Q) (q : V)
    (reciprocity : ∑ v, e v = 0) (others : ∀ v, v ≠ q → e v = 0) : e q = 0 := by
  rwa [Fintype.sum_eq_single q others] at reciprocity

#print axioms range_of_annihilator
#print axioms local_range_of_annihilator
#print axioms reciprocity_at_one
end NewProof.Selmer
