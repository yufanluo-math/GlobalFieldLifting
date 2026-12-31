module

public import NewProof.SelmerScalarCup

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Finite cyclotomic coordinates on additive characters

The embedded ℤ/m is exactly the m-torsion of ℚ/ℤ. Inverting this
embedding on additive characters of ℤ/m-modules requires no
freeness or field hypothesis.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NewProof.Moving.Number Standard
variable {m : ℕ} [NeZero m]

def digit (m : ℕ) [NeZero m] := Function.invFun (embed m)

theorem digit_embed (x : ZMod m) : digit m (embed m x) = x :=
  Function.leftInverse_invFun (embed_inj m) _

theorem embed_digit {x : RationalCircle} (h : m • x = 0) : embed m (digit m x) = x :=
  Function.invFun_eq (embed_range h)

theorem embed_zero (x : ZMod m) : m • embed m x = 0 := by
  rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]

variable {A : Type} [AddCommGroup A] [Module (ZMod m) A]

theorem killed (m : ℕ) [Module (ZMod m) A] (x : A) : m • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m),ZMod.natCast_self,zero_smul]

theorem character_killed (m : ℕ) [Module (ZMod m) A] (f : A →+ RationalCircle) (x : A) :
    m • f x = 0 := by rw [← map_nsmul,killed m,map_zero]

def readCharacter (m : ℕ) [NeZero m] [Module (ZMod m) A] (f : A →+ RationalCircle) :
    A →ₗ[ZMod m] ZMod m :=
  AddMonoidHom.toZModLinearMap _ (AddMonoidHom.mk' (fun x => digit m (f x)) (by
    intro x y
    apply embed_inj m
    rw [map_add (embed m),embed_digit (character_killed m f _),embed_digit (character_killed m f _),
      embed_digit (character_killed m f _),map_add]))

theorem readCharacter_apply (f : A →+ RationalCircle) (x : A) :
    embed m (readCharacter m f x) = f x := embed_digit (character_killed m f _)

theorem toCircle_bijective (m : ℕ) [NeZero m] [Module (ZMod m) A] :
    Function.Bijective (fun f : A →ₗ[ZMod m] ZMod m => (embed m).comp f.toAddMonoidHom) := by
  constructor
  · intro f g h
    exact LinearMap.ext fun x => embed_inj m (DFunLike.congr_fun h x)
  · intro f
    exact ⟨readCharacter m f,AddMonoidHom.ext (readCharacter_apply f)⟩

#print axioms toCircle_bijective
end NewProof.Selmer.Unified
