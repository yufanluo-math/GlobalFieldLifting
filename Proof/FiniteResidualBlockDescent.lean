module

public import FiniteResidualMatrixField
public import DependentBlockDiagonalGL
public import Mathlib.Data.Fintype.Option

@[expose] public section


noncomputable section
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 490000

namespace LiftingCharZero.CHT

open Matrix
open scoped MatrixGroups

universe u

variable {k K Γ : Type*} {J : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
variable [Algebra.IsAlgebraic k K]
variable [Group Γ] [Finite Γ] [Fintype J] [DecidableEq J]
variable (D : J → Type u) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

/-- An actual block decomposition over an algebraic extension
descends to one finite extension of the original finite residue
field. The same change-of-coordinates matrix and each original
block matrix are recovered exactly after scalar extension. -/
theorem finite_residual_block_descent
    (ρ : Γ →* GL (Σ j, D j) k)
    (C : GL (Σ j, D j) K) (τ : ∀ j, Γ →* GL (D j) K)
    (hC : ∀ g, GeneralLinearGroup.map (algebraMap k K) (ρ g) * C =
      C * dependentBlockDiagonalGL D (fun j => τ j g)) :
    ∃ (E : IntermediateField k K) (_ : Finite E)
      (C₀ : GL (Σ j, D j) E) (τ₀ : ∀ j, Γ →* GL (D j) E),
      GeneralLinearGroup.map E.subtype C₀ = C ∧
      (∀ j, (GeneralLinearGroup.map E.subtype).comp (τ₀ j) = τ j) ∧
      ∀ g, GeneralLinearGroup.map (algebraMap k E) (ρ g) * C₀ =
        C₀ * dependentBlockDiagonalGL D (fun j => τ₀ j g) := by
  letI : Fintype Γ := Fintype.ofFinite Γ
  let n : Option (J × Γ) → Type _ := fun a => match a with
    | none => Σ j, D j
    | some a => D a.1
  letI : ∀ a, Fintype (n a) := fun a => match a with
    | none => inferInstanceAs (Fintype (Σ j, D j))
    | some a => inferInstanceAs (Fintype (D a.1))
  letI : ∀ a, DecidableEq (n a) := fun a => match a with
    | none => inferInstanceAs (DecidableEq (Σ j, D j))
    | some a => inferInstanceAs (DecidableEq (D a.1))
  let U (a : Option (J × Γ)) : GL (n a) K := match a with
    | none => C
    | some (j,g) => τ j g
  obtain ⟨E, hE, V, hV⟩ := exists_finite_residue_field_of_matrix_units (k := k) n U
  let φ : E →+* K := E.subtype
  have hmap {I : Type u} [Fintype I] [DecidableEq I] :
      Function.Injective (fun X : GL I E => GeneralLinearGroup.map φ X) := by
    intro A B h
    apply Units.ext
    exact Matrix.map_injective Subtype.val_injective (congrArg Units.val h)
  let C₀ : GL (Σ j, D j) E := V none
  have hC₀ : GeneralLinearGroup.map E.subtype C₀ = C := hV none
  have hτ₀ (j : J) (g : Γ) : GeneralLinearGroup.map E.subtype (V (some (j,g))) = τ j g :=
    hV (some (j,g))
  let τ₀ (j : J) : Γ →* GL (D j) E :=
    { toFun := fun g => V (some (j,g))
      map_one' := by
        apply (hmap (I := D j))
        change GeneralLinearGroup.map E.subtype (V (some (j,1))) =
          GeneralLinearGroup.map E.subtype (1 : GL (D j) E)
        rw [map_one]
        exact (hτ₀ j 1).trans (map_one (τ j))
      map_mul' := fun g h => by
        apply (hmap (I := D j))
        change GeneralLinearGroup.map E.subtype (V (some (j,g * h))) =
          GeneralLinearGroup.map E.subtype (V (some (j,g)) * V (some (j,h)))
        rw [map_mul, hτ₀ j (g * h), hτ₀ j g, hτ₀ j h, map_mul] }
  refine ⟨E, hE, C₀, τ₀, hC₀, fun j => MonoidHom.ext (hτ₀ j), ?_⟩
  intro g
  apply (hmap (I := Σ j, D j))
  change GeneralLinearGroup.map E.subtype (GeneralLinearGroup.map (algebraMap k E) (ρ g) * C₀) =
    GeneralLinearGroup.map E.subtype (C₀ * dependentBlockDiagonalGL D (fun j => τ₀ j g))
  rw [map_mul, map_mul, hC₀, dependentBlockDiagonalGL_red]
  have hB : (fun j => GeneralLinearGroup.map E.subtype (τ₀ j g)) = fun j => τ j g :=
    funext (fun j => hτ₀ j g)
  rw [hB]
  change GeneralLinearGroup.map (algebraMap k K) (ρ g) * C = _
  exact hC g

#print axioms finite_residual_block_descent

end LiftingCharZero.CHT
