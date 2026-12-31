module

public import NewProof.FramedTensorQuotient
public import NewProof.FramedFunctor

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Universal properties of the two scalar maps

Restriction along 1 tensor B and extension along the coefficient ring
are inverse constructions on the same framed points.
-/
noncomputable section
namespace NewProof.Framed
open Matrix Algebra.TensorProduct
open scoped TensorProduct
variable {W S B C A : Type*} [CommRing W] [CommRing S] [CommRing B] [CommRing C] [CommRing A]
    [Algebra W S] [Algebra W B] [Algebra S C]

def tensorIn (e : S ⊗[W] B ≃ₐ[S] C) : B →+* C :=
  e.toRingEquiv.toRingHom.comp (includeRight (R := W) (A := S)).toRingHom

variable (e : S ⊗[W] B ≃ₐ[S] C)

theorem tensorIn_apply (x : S) (b : B) :
    e (x ⊗ₜ[W] b) = algebraMap S C x * tensorIn e b := by
  have he : algebraMap S C x = e (x ⊗ₜ[W] (1:B)) := (e.commutes x).symm
  rw [he]
  change _ = e _ * e ((1:S) ⊗ₜ[W] b)
  rw [← map_mul,tmul_mul_tmul,mul_one,one_mul]

theorem tensorIn_base (x : W) :
    tensorIn e (algebraMap W B x) = algebraMap S C (algebraMap W S x) := by
  change e ((1:S) ⊗ₜ[W] algebraMap W B x) = _
  rw [Algebra.algebraMap_eq_smul_one,← TensorProduct.smul_tmul,
    Algebra.smul_def,mul_one,tensorIn_apply,map_one,mul_one]

theorem tensorIn_ext {g h : C →+* A} (hbase : ∀ x, g (algebraMap S C x) = h (algebraMap S C x))
    (hs : ∀ b, g (tensorIn e b) = h (tensorIn e b)) : g = h := by
  apply RingHom.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero,map_zero]
  | tmul a b => rw [tensorIn_apply,map_mul,map_mul,hbase,hs]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

variable [Algebra S A] [Algebra W A] [IsScalarTower W S A]

def tensorExtend (f : B →ₐ[W] A) : C →ₐ[S] A :=
  (Algebra.TensorProduct.lift (Algebra.ofId S A) f (fun _ _ => Commute.all _ _)).comp
    e.symm.toAlgHom

theorem tensorExtend_apply (f : B →ₐ[W] A) (x : B) : tensorExtend e f (tensorIn e x) = f x := by
  change Algebra.TensorProduct.lift (Algebra.ofId S A) f (fun _ _ => Commute.all _ _)
    (e.symm (e ((1:S) ⊗ₜ[W] x))) = _
  rw [AlgEquiv.symm_apply_apply,lift_tmul,map_one,one_mul]

def tensorRestrict (g : C →ₐ[S] A) : B →ₐ[W] A where
  toRingHom := g.toRingHom.comp (tensorIn e)
  commutes' x := by
    change g (tensorIn e (algebraMap W B x)) = algebraMap W A x
    rw [tensorIn_base,g.commutes,IsScalarTower.algebraMap_apply W S A]

theorem tensorRestrict_extend (f : B →ₐ[W] A) :
    tensorRestrict e (tensorExtend e f) = f := AlgHom.ext (tensorExtend_apply e f)

theorem tensorRestrict_injective : Function.Injective (tensorRestrict e (A := A)) := by
  intro g h eq
  have he : g.toRingHom = h.toRingHom :=
    tensorIn_ext e (fun a => (g.commutes a).trans (h.commutes a).symm)
      (fun b => DFunLike.congr_fun eq b)
  exact AlgHom.ext (fun x => DFunLike.congr_fun he x)

#print axioms tensorRestrict_extend
end NewProof.Framed
