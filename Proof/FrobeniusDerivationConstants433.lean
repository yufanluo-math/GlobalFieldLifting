module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.CharP.Frobenius

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

private def derivationConstants433 (D : Derivation k L L) : Subfield L where
  carrier := {x | D x = 0}
  zero_mem' := D.map_zero
  one_mem' := D.map_one_eq_zero
  add_mem' := fun hx hy => by
    change D (_ + _) = 0
    rw [D.map_add, hx, hy, add_zero]
  neg_mem' := fun hx => by
    change D (-_) = 0
    rw [map_neg, hx, neg_zero]
  mul_mem' := fun hx hy => by
    change D (_ * _) = 0
    rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  inv_mem' := fun x hx => by
    change D (x⁻¹) = 0
    rw [D.leibniz_inv, hx, smul_zero]

/-- A derivation on a field of characteristic `p` is determined by its
values on any family generating the field over the actual Frobenius image. -/
theorem derivation_eq_zero_of_adjoin_frobenius_image_eq_top433 {p : ℕ}
    [CharP L p] [ExpChar L p] (D : Derivation k L L) (s : Set L)
    (hg : IntermediateField.adjoin (frobenius L p).fieldRange s = ⊤)
    (hs : ∀ x ∈ s, D x = 0) : D = 0 := by
  let E := derivationConstants433 D
  have hpow (x : L) : D (x ^ p) = 0 := by
    rw [D.leibniz_pow, ← Nat.cast_smul_eq_nsmul L, CharP.cast_eq_zero, zero_smul]
  have hF : Set.range (algebraMap (frobenius L p).fieldRange L) ⊆ E := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨t, ht⟩ := RingHom.mem_fieldRange.mp x.property
    change D (x : L) = 0
    rw [← ht]
    exact hpow t
  have hE : (IntermediateField.adjoin (frobenius L p).fieldRange s).toSubfield ≤ E :=
    IntermediateField.adjoin_le_subfield (frobenius L p).fieldRange s hF hs
  apply Derivation.ext
  intro x
  change D x = 0
  have hx : x ∈ IntermediateField.adjoin (frobenius L p).fieldRange s := by
    rw [hg]
    exact IntermediateField.mem_top
  exact hE hx

#print axioms derivation_eq_zero_of_adjoin_frobenius_image_eq_top433

end LiftingCharZero.PadicFixedDeterminant
