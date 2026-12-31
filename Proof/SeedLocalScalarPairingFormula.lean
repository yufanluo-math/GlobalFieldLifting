module

public import GroundTheory.ProfiniteCohomology.PoincareDuality.Torsion

@[expose] public section


/-! Expand the normalized scalar local cup pairing from the two marks.
The formulation uses integer actions on the native cohomology groups. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh

variable {H : Type} [AddCommGroup H] (n : ℕ)
  (cup : H →+ H →+ QZ) (frob inertia : H)

theorem seedLocalScalarPairing_formula
    (ff : cup frob frob = 0) (ii : cup inertia inertia = 0)
    (fi : cup frob inertia = zmodToQZ n 1) (iF : cup inertia frob = -zmodToQZ n 1)
    (a b c d : ZMod n) :
    cup ((ZMod.cast a : ℤ) • frob + (ZMod.cast b : ℤ) • inertia)
        ((ZMod.cast c : ℤ) • frob + (ZMod.cast d : ℤ) • inertia) = zmodToQZ n (a * d - b * c) := by
  have hmul (x y : ZMod n) : (ZMod.cast x : ℤ) • ((ZMod.cast y : ℤ) • zmodToQZ n 1) =
      zmodToQZ n (x * y) := by
    rw [← map_zsmul, ← map_zsmul]
    congr 1
    rw [zsmul_eq_mul, zsmul_eq_mul, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast, mul_one]
  simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
    ff, ii, fi, iF, zsmul_zero, zero_add, add_zero, smul_neg, hmul, sub_eq_add_neg]
  rw [map_neg, mul_comm c b, mul_comm d a, add_comm]

#print axioms seedLocalScalarPairing_formula

end LiftingAudit
