module

public import FormalFrobeniusBasis433
public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.RingTheory.LocalRing.Length

@[expose] public section


/-! Compare the ordinary residue field of the target of absolute Frobenius
with the original residue field carrying the Frobenius scalar action. -/

noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open IsLocalRing

variable {T : Type*} [CommRing T] [IsLocalRing T] {p : ℕ}

instance : IsLocalRing (FrobeniusTarget433 T p) :=
  (frobeniusTargetEquiv433 T p).symm.isLocalRing

instance : IsLocalHom (frobeniusTargetEquiv433 T p).toRingHom :=
  IsLocalHom.of_surjective _ (frobeniusTargetEquiv433 T p).surjective

/-- The residue characteristic remains `p` when the local source ring has
characteristic the prime `p`. -/
theorem residueField_expChar_of_prime433 [CharP T p] (hp : p.Prime) :
    ExpChar (ResidueField T) p := by
  have : CharP (ResidueField T) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (residue T), CharP.cast_eq_zero, map_zero])
  exact ExpChar.prime hp

/-- The residue field of the target ring, identified through the same ring
equivalence that identifies the target's underlying ring with the source. -/
def frobeniusResidueRingEquiv433 :
    ResidueField (FrobeniusTarget433 T p) ≃+* ResidueField T :=
  ResidueField.mapEquiv (frobeniusTargetEquiv433 T p)

variable [ExpChar T p]

instance : IsLocalHom (algebraMap T (FrobeniusTarget433 T p)) := by
  refine ⟨fun x hx => ?_⟩
  have h := hx.map (frobeniusTargetEquiv433 T p).toRingHom
  change IsUnit (frobeniusTargetEquiv433 T p (algebraMap T (FrobeniusTarget433 T p) x)) at h
  rw [frobeniusTargetEquiv433_algebraMap] at h
  exact isUnit_of_dvd_unit (dvd_pow_self x (expChar_ne_zero T p)) h

@[simp] theorem frobeniusResidueRingEquiv433_algebraMap (x : ResidueField T) :
    (frobeniusResidueRingEquiv433 (T := T) (p := p))
      (algebraMap (ResidueField T) (ResidueField (FrobeniusTarget433 T p)) x) = x ^ p := by
  obtain ⟨a, rfl⟩ := residue_surjective x
  rw [ResidueField.algebraMap_residue]
  change ResidueField.map (frobeniusTargetEquiv433 T p).toRingHom
    (residue _ (algebraMap T (FrobeniusTarget433 T p) a)) = _
  rw [ResidueField.map_residue]
  change residue T (frobeniusTargetEquiv433 T p (algebraMap T (FrobeniusTarget433 T p) a)) = _
  rw [frobeniusTargetEquiv433_algebraMap, map_pow]

/-- The actual residue algebra map becomes absolute Frobenius under the
underlying residue ring equivalence. -/
theorem frobeniusResidueRingEquiv433_comp_algebraMap [ExpChar (ResidueField T) p] :
    (frobeniusResidueRingEquiv433 (T := T) (p := p)).toRingHom.comp
      (algebraMap (ResidueField T) (ResidueField (FrobeniusTarget433 T p))) =
        frobenius (ResidueField T) p := by
  apply RingHom.ext
  intro x
  exact frobeniusResidueRingEquiv433_algebraMap x

/-- Restating the residue field comparison as an equivalence over the
source residue field records the Frobenius scalar action literally. -/
def frobeniusResidueAlgEquiv433 [ExpChar (ResidueField T) p] :
    ResidueField (FrobeniusTarget433 T p) ≃ₐ[ResidueField T]
      FrobeniusTarget433 (ResidueField T) p :=
  AlgEquiv.ofRingEquiv
    (f := (frobeniusResidueRingEquiv433 (T := T) (p := p)).trans
      (frobeniusTargetEquiv433 (ResidueField T) p).symm)
    (fun x => by
      apply (frobeniusTargetEquiv433 (ResidueField T) p).injective
      change (frobeniusTargetEquiv433 (ResidueField T) p)
        ((frobeniusTargetEquiv433 (ResidueField T) p).symm
          (frobeniusResidueRingEquiv433
            (algebraMap (ResidueField T) (ResidueField (FrobeniusTarget433 T p)) x))) = _
      rw [RingEquiv.apply_symm_apply, frobeniusResidueRingEquiv433_algebraMap,
        frobeniusTargetEquiv433_algebraMap])

theorem frobeniusResidue_length_eq433 [ExpChar (ResidueField T) p] :
    Module.length (ResidueField T) (ResidueField (FrobeniusTarget433 T p)) =
      Module.length (ResidueField T) (FrobeniusTarget433 (ResidueField T) p) :=
  (frobeniusResidueAlgEquiv433 (T := T) (p := p)).toLinearEquiv.length_eq

#print axioms frobeniusResidueRingEquiv433_comp_algebraMap
#print axioms frobeniusResidue_length_eq433

end LiftingCharZero.PadicFixedDeterminant
