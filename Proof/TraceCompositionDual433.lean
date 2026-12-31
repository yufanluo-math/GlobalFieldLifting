module

public import Mathlib.RingTheory.Trace.Basic

@[expose] public section


/-! The lower-field dual of a vector space is obtained by composing
its upper-field dual with the field trace. -/

noncomputable section

namespace LiftingAudit

open Algebra

set_option Elab.async false

variable {F k V : Type*} [Field F] [Field k] [Algebra F k]
  [FiniteDimensional F k] [Algebra.IsSeparable F k]
  [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower F k V]

private abbrev traceScalarDual433 (F k : Type*) [Field F] [Field k] [Algebra F k]
    [FiniteDimensional F k] [Algebra.IsSeparable F k] :=
  (Algebra.traceForm F k).toDual (traceForm_nondegenerate F k)

private def traceLiftValue433 (f : V →ₗ[F] F) (x : V) : k :=
  (traceScalarDual433 F k).symm
    (f.comp ((LinearMap.toSpanSingleton k V x).restrictScalars F))

private theorem traceLiftValue_mul433 (f : V →ₗ[F] F) (x : V) (a : k) :
    Algebra.trace F k (traceLiftValue433 f x * a) = f (a • x) := by
  change (traceScalarDual433 F k)
    ((traceScalarDual433 F k).symm
      (f.comp ((LinearMap.toSpanSingleton k V x).restrictScalars F))) a = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private def traceFunctionalLift433 (f : V →ₗ[F] F) : V →ₗ[k] k where
  toFun := traceLiftValue433 f
  map_add' x y := by
    apply (traceScalarDual433 F k).injective
    ext a
    change Algebra.trace F k (traceLiftValue433 f (x + y) * a) =
      Algebra.trace F k ((traceLiftValue433 f x + traceLiftValue433 f y) * a)
    rw [add_mul, map_add, traceLiftValue_mul433, traceLiftValue_mul433,
      traceLiftValue_mul433, smul_add, map_add]
  map_smul' c x := by
    apply (traceScalarDual433 F k).injective
    ext a
    change Algebra.trace F k (traceLiftValue433 f (c • x) * a) =
      Algebra.trace F k ((c * traceLiftValue433 f x) * a)
    rw [traceLiftValue_mul433, smul_smul, mul_comm c (traceLiftValue433 f x),
      mul_assoc, traceLiftValue_mul433, mul_comm a c]

def traceCompositionDual433 : (V →ₗ[k] k) ≃+ (V →ₗ[F] F) where
  toFun f := (Algebra.trace F k).comp (f.restrictScalars F)
  invFun := traceFunctionalLift433
  left_inv f := by
    ext x
    apply (traceScalarDual433 F k).injective
    ext a
    change Algebra.trace F k
        (traceLiftValue433 ((Algebra.trace F k).comp (f.restrictScalars F)) x * a) =
      Algebra.trace F k (f x * a)
    rw [traceLiftValue_mul433]
    change Algebra.trace F k (f (a • x)) = _
    rw [map_smul, smul_eq_mul, mul_comm a (f x)]
  right_inv f := by
    ext x
    change Algebra.trace F k (traceLiftValue433 f x) = f x
    simpa only [mul_one, one_smul] using traceLiftValue_mul433 f x (1 : k)
  map_add' f g := by
    ext x
    exact map_add (Algebra.trace F k) (f x) (g x)

theorem traceCompositionDual433_apply (f : V →ₗ[k] k) (x : V) :
    traceCompositionDual433 (F := F) f x = Algebra.trace F k (f x) := rfl

#print axioms traceCompositionDual433
#print axioms traceCompositionDual433_apply

end LiftingAudit
