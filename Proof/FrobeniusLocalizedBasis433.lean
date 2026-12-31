module

public import FormalFrobeniusBasis433
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

/-- A basis for the absolute Frobenius remains a basis for the absolute
Frobenius after localization. A fraction with denominator `s` is written
with denominator `s ^ p` to establish the localized-module property. -/
def frobeniusLocalizedBasis433 {R L ι : Type*} [CommRing R] [CommRing L]
    {p : ℕ} [ExpChar R p] [ExpChar L p] [Algebra R L] (M : Submonoid R)
    [IsLocalization M L] (hp : p ≠ 0)
    (b : Module.Basis ι R (FrobeniusTarget433 R p)) :
    Module.Basis ι L (FrobeniusTarget433 L p) := by
  cases p with
  | zero => exact (hp rfl).elim
  | succ q =>
    let T := FrobeniusTarget433 R (q + 1)
    let U := FrobeniusTarget433 L (q + 1)
    let eR : T ≃+* R := frobeniusTargetEquiv433 R (q + 1)
    let eL : U ≃+* L := frobeniusTargetEquiv433 L (q + 1)
    letI : Algebra R U := ((algebraMap L U).comp (algebraMap R L)).toAlgebra
    letI : IsScalarTower R L U := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hscalarR (r : R) (x : T) : eR (r • x) = r ^ (q + 1) * eR x := by
      rw [Algebra.smul_def, map_mul]
      rfl
    have hscalarL (r : R) (x : U) :
        eL (r • x) = (algebraMap R L r) ^ (q + 1) * eL x := by
      rw [Algebra.smul_def, map_mul]
      rfl
    let f : T →ₗ[R] U :=
      { toFun := fun x => eL.symm (algebraMap R L (eR x))
        map_add' := fun x y => by simp only [map_add]
        map_smul' := fun r x => by
          apply eL.injective
          change eL (eL.symm (algebraMap R L (eR (r • x)))) =
            eL (r • eL.symm (algebraMap R L (eR x)))
          simp only [RingEquiv.apply_symm_apply, hscalarR, hscalarL, map_mul, map_pow] }
    have hf (x : T) : eL (f x) = algebraMap R L (eR x) := eL.apply_symm_apply _
    letI : IsLocalizedModule M f :=
      { map_units := fun s => by
          have h : IsUnit (algebraMap R U (s : R)) :=
            ((IsLocalization.map_units L s).pow (q + 1)).map eL.symm.toRingHom
          rw [← (Algebra.lmul R U).commutes]
          exact h.map (Algebra.lmul R U).toRingHom
        surj := fun y => by
          obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj M (eL y)
          refine ⟨⟨eR.symm (a * (s : R) ^ q), s⟩, eL.injective ?_⟩
          simp only [Submonoid.smul_def, hscalarL, hf, RingEquiv.apply_symm_apply,
            map_mul, map_pow, pow_succ]
          calc
            _ = (eL y * algebraMap R L (s : R)) * (algebraMap R L (s : R)) ^ q := by
              ac_rfl
            _ = _ := by rw [hs]
        exists_of_eq := fun {x y} h => by
          have he := congrArg eL h
          rw [hf, hf] at he
          obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := M) he
          refine ⟨s, eR.injective ?_⟩
          simp only [Submonoid.smul_def, hscalarR, pow_succ, mul_assoc, hs] }
    exact b.ofIsLocalizedModule L M f

#print axioms frobeniusLocalizedBasis433

end LiftingCharZero.PadicFixedDeterminant
