module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section


noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 360000

namespace LiftingCharZero.CHT

open Matrix
open scoped MatrixGroups

variable {k K B : Type*} [Field k] [Finite k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

/-- Every finite family of coefficients in an algebraic extension of
the original finite residue field lies in a finite intermediate
residue field. -/
theorem exists_finite_residue_field_of_values [Finite B] (f : B → K) :
    ∃ E : IntermediateField k K, Finite E ∧ ∀ b, f b ∈ E := by
  let s := Set.range f
  letI : Finite s := (Set.finite_range f).to_subtype
  let E := IntermediateField.adjoin k s
  letI : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isIntegral (K := k)).1 x)
  let b := Module.finBasis k E
  refine ⟨E, Finite.of_injective b.equivFun b.equivFun.injective, ?_⟩
  exact fun j => IntermediateField.subset_adjoin k s ⟨j, rfl⟩

variable [Finite B] (D : B → Type*) [∀ b, Fintype (D b)] [∀ b, DecidableEq (D b)]

/-- A finite family of invertible matrices, possibly of different
sizes, descends to one finite residue extension. Both matrices and
their actual inverses have precisely their original extended entries. -/
theorem exists_finite_residue_field_of_matrix_units (U : ∀ b, GL (D b) K) :
    ∃ (E : IntermediateField k K) (_ : Finite E) (L : ∀ b, GL (D b) E),
      ∀ b, GeneralLinearGroup.map E.subtype (L b) = U b := by
  let f (b : (Σ b, D b × D b) × Bool) :=
    if b.2 then (U b.1.1).inv b.1.2.1 b.1.2.2 else (U b.1.1).val b.1.2.1 b.1.2.2
  obtain ⟨E, hE, hF⟩ := exists_finite_residue_field_of_values (k := k) f
  let φ := E.subtype
  let A (b : B) (e : Bool) : Matrix (D b) (D b) E :=
    fun i j => ⟨f (⟨b, (i,j)⟩, e), hF (⟨b, (i,j)⟩, e)⟩
  have hV (b : B) : (A b false).map φ = (U b).val := rfl
  have hI (b : B) : (A b true).map φ = (U b).inv := rfl
  have hφ (b : B) : Function.Injective (fun X : Matrix (D b) (D b) E => X.map φ) :=
    Matrix.map_injective Subtype.val_injective
  have hOne (b : B) : (1 : Matrix (D b) (D b) E).map φ = 1 :=
    Matrix.map_one φ (map_zero φ) (map_one φ)
  let L (b : B) : GL (D b) E :=
    ⟨A b false, A b true,
      by
        apply hφ b
        change (A b false * A b true).map φ = (1 : Matrix (D b) (D b) E).map φ
        rw [Matrix.map_mul (f := φ), hV, hI, (U b).val_inv, hOne],
      by
        apply hφ b
        change (A b true * A b false).map φ = (1 : Matrix (D b) (D b) E).map φ
        rw [Matrix.map_mul (f := φ), hV, hI, (U b).inv_val, hOne]⟩
  exact ⟨E, hE, L, fun b => Units.ext (hV b)⟩

#print axioms exists_finite_residue_field_of_values
#print axioms exists_finite_residue_field_of_matrix_units

end LiftingCharZero.CHT
