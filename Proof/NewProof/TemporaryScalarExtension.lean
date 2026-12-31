module

public import GroundTheory.ProfiniteCohomology.PoincareDuality.Torsion
public import Mathlib.Algebra.Module.ZMod

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Extending finite-exponent scalar invariants

The cyclic ring ℤ/m is injective over itself. We use the checked
extension theorem through ℚ/ℤ, so no field or direct summand hypothesis
is placed on the submodule of local two-cocycles.
-/
noncomputable section
namespace NewProof.Temporary.PT
open GroundTheory.ProfCoh
variable {m : ℕ} [NeZero m]

theorem extend_scalar {M : Type} [AddCommGroup M] [Module (ZMod m) M]
    (N : Submodule (ZMod m) M) (f : N →ₗ[ZMod m] ZMod m) :
    ∃ g : M →ₗ[ZMod m] ZMod m, ∀ x : N, g x = f x := by
  have killed (x : M) : m • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod m),ZMod.natCast_self,zero_smul]
  obtain ⟨g,hg⟩ := zmod_exists_comp_eq_of_ker_le killed N.subtype.toAddMonoidHom
    f.toAddMonoidHom (by
      intro x hx
      have he : x = 0 := Subtype.ext (show x.val = 0 from hx)
      rw [he]
      exact AddSubgroup.zero_mem _)
  exact ⟨g.toZModLinearMap m,fun x => DFunLike.congr_fun hg x⟩

#print axioms extend_scalar
end NewProof.Temporary.PT
end
