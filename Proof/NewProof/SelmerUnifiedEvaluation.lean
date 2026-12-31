module

public import NewProof.SelmerUnifiedDigits

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Evaluation by a finite cyclic Cartier dual

Every additive character of a ℤ/m-module has a unique ℤ/m-valued
lift under x ↦ x/m. This supplies the exact perfectness required by
the compact trace without choosing any free basis.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NewProof.Moving.Number
set_option maxRecDepth 7000
set_option maxHeartbeats 380000
variable {m : ℕ} [NeZero m] {M : Type} [AddCommGroup M] [Module (ZMod m) M]

def cyclicPairing (m : ℕ) [NeZero m] (M : Type) [AddCommGroup M] [Module (ZMod m) M] :
    Pairing (ZMod m) M (M →ₗ[ZMod m] ZMod m) RationalCircle where
  pair := AddMonoidHom.mk' (fun x =>
    AddMonoidHom.mk' (fun y => embed m (y x)) (by
      intro y z
      rw [LinearMap.add_apply,map_add])) (by
        intro x y
        apply AddMonoidHom.ext
        intro z
        change embed m (z (x+y)) = embed m (z x) + embed m (z y)
        rw [map_add,map_add])
  balanced := by
    intro a x y
    change embed m (a • y x) = embed m (y (a • x))
    rw [map_smul y]

theorem pairing_bijective : Function.Bijective (cyclicPairing m M).pair.flip :=
  toCircle_bijective m

#print axioms pairing_bijective
end NewProof.Selmer.Unified
