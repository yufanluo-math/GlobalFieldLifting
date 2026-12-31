module

public import OriginalCoefficientOrderContainsWittOfItsOwnResidue433

@[expose] public section


noncomputable section

open scoped Padic
open IsLocalRing

namespace LiftingAudit.NumberField

variable (p : ℕ) [Fact p.Prime]
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra ℤ_[p] R] [Module.Finite ℤ_[p] R] [IsAdicComplete (maximalIdeal R) R]
  [Finite (ResidueField R)] [CharP (ResidueField R) p]

local notation "k" => ResidueField R
local notation "W" => WittVector p k

local instance : Algebra ℤ_[p] W :=
  ((WittVector.map (ZMod.castHom (dvd_refl p) k)).comp (WittVector.equiv p).symm.toRingHom).toAlgebra

/-- For the original finite p-adic coefficient order, the Witt subring of its
actual residue field gives a finite coefficient extension with that same residue.
The original residue and original uniformizer are the inputs to the BIP base change. -/
theorem actualPadicCoefficientOrderHasTheSameResidueAsItsWittSubring433
    (hbase : Function.Injective (algebraMap ℤ_[p] R)) :
    ∃ (A : Algebra W R) (t : R),
      letI := A
      Module.Finite W R ∧ IsScalarTower ℤ_[p] W R ∧
      Function.Injective (algebraMap W R) ∧
      Function.Surjective (residue R) ∧
      (residue R).comp (algebraMap W R) = (WittVector.constantCoeff : W →+* k) ∧
      algebraMap W R (p : W) ∈ maximalIdeal R ∧
      RingHom.ker (residue R) = Ideal.span {t} := by
  obtain ⟨j, hj, hread⟩ := originalCoefficientOrderContainsWittOfItsOwnResidue433 p R hbase
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  let A : Algebra W R := j.toRingHom.toAlgebra
  let : Algebra W R := A
  let htower : IsScalarTower ℤ_[p] W R := IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
  have hpin : algebraMap W R (p : W) ∈ maximalIdeal R := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ((residue R).comp j.toRingHom) (p : W) = 0
    rw [hread, map_natCast, CharP.cast_eq_zero k p]
  refine ⟨A, t, Module.Finite.of_restrictScalars_finite ℤ_[p] W R, htower,
    hj, residue_surjective, hread, hpin, ?_⟩
  rw [IsLocalRing.ker_residue, ht.maximalIdeal_eq]

#print axioms actualPadicCoefficientOrderHasTheSameResidueAsItsWittSubring433

end LiftingAudit.NumberField
