module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section


/-! Descend a derivation to an ideal quotient and extend it to a fraction
field, keeping its given values through both ring maps. -/

noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

section Dual

variable {k A L : Type*} [CommRing k] [CommRing A] [CommRing L]
  [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L]

/-- The dual-number map determined by a derivation into an algebra. -/
private def derivationDualHom433 (D : Derivation k A L) : A →ₐ[k] TrivSqZeroExt L L where
  toFun a := ⟨algebraMap A L a, D a⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero D)
  map_one' := TrivSqZeroExt.ext (map_one _) D.map_one_eq_zero
  map_add' a b := TrivSqZeroExt.ext (map_add _ _ _) (map_add D a b)
  map_mul' a b := by
    apply TrivSqZeroExt.ext (map_mul _ _ _)
    change D (a * b) = (algebraMap A L a) • D b + MulOpposite.op (algebraMap A L b) • D a
    rw [op_smul_eq_smul, D.leibniz]
    change a • D b + b • D a = (algebraMap A L a) * D b + (algebraMap A L b) * D a
    rw [Algebra.smul_def, Algebra.smul_def]
  commutes' t := by
    rw [TrivSqZeroExt.algebraMap_eq_inl']
    exact TrivSqZeroExt.ext (IsScalarTower.algebraMap_apply k A L t).symm (D.map_algebraMap t)

omit [IsScalarTower k A L] in
/-- The second component of a dual-number map with the prescribed first
component is a derivation into the scalar algebra. -/
private def derivationOfDualHom433 (f : A →ₐ[k] TrivSqZeroExt L L)
    (hfst : ∀ a, (f a).fst = algebraMap A L a) : Derivation k A L where
  toLinearMap := ((TrivSqZeroExt.sndHom L L).restrictScalars k).comp f.toLinearMap
  map_one_eq_zero' := by
    change (f 1).snd = 0
    rw [map_one, TrivSqZeroExt.snd_one]
  leibniz' a b := by
    change (f (a * b)).snd = a • (f b).snd + b • (f a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_smul]
    change (algebraMap A L a) * (f b).snd + (algebraMap A L b) * (f a).snd = _
    rw [Algebra.smul_def, Algebra.smul_def]

end Dual

section Quotient

variable {k A L : Type*} [CommRing k] [CommRing A] [CommRing L] [Algebra k A]
  [Algebra k L] [Algebra A L] [IsScalarTower k A L]
variable (I : Ideal A) [Algebra (A ⧸ I) L] [IsScalarTower A (A ⧸ I) L]

private def quotientDualHom433 (D : Derivation k A L) (hD : ∀ a ∈ I, D a = 0) :
    (A ⧸ I) →ₐ[k] TrivSqZeroExt L L :=
  Ideal.Quotient.liftₐ I (derivationDualHom433 D) fun a ha => by
    apply TrivSqZeroExt.ext
    · change algebraMap A L a = 0
      rw [IsScalarTower.algebraMap_apply A (A ⧸ I) L]
      change algebraMap (A ⧸ I) L (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    · exact hD a ha

private theorem quotientDualHom433_mk (D : Derivation k A L) (hD : ∀ a ∈ I, D a = 0)
    (a : A) : quotientDualHom433 I D hD (Ideal.Quotient.mk I a) = derivationDualHom433 D a :=
  rfl

/-- A derivation killing an ideal descends to its actual ideal quotient
with values in the same scalar algebra. -/
def derivationIdealQuotient433 (D : Derivation k A L) (hD : ∀ a ∈ I, D a = 0) :
    Derivation k (A ⧸ I) L :=
  derivationOfDualHom433 (quotientDualHom433 I D hD) fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [quotientDualHom433_mk]
    exact IsScalarTower.algebraMap_apply A (A ⧸ I) L a

@[simp] theorem derivationIdealQuotient433_mk (D : Derivation k A L) (hD : ∀ a ∈ I, D a = 0)
    (a : A) : derivationIdealQuotient433 I D hD (Ideal.Quotient.mk I a) = D a := by
  change (quotientDualHom433 I D hD (Ideal.Quotient.mk I a)).snd = D a
  rw [quotientDualHom433_mk]
  rfl

end Quotient

section FractionField

variable {k A L : Type*} [CommRing k] [CommRing A] [Field L]
  [Algebra k A] [Algebra k L] [Algebra A L] [IsScalarTower k A L] [IsFractionRing A L]

private theorem derivationDualHom433_isUnit (D : Derivation k A L) (s : nonZeroDivisors A) :
    IsUnit (derivationDualHom433 D s) :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (IsLocalization.map_units L s)

private def fractionDualHom433 (D : Derivation k A L) : L →ₐ[k] TrivSqZeroExt L L :=
  IsLocalization.liftAlgHom (derivationDualHom433_isUnit D)

private theorem fractionDualHom433_algebraMap (D : Derivation k A L) (a : A) :
    fractionDualHom433 D (algebraMap A L a) = derivationDualHom433 D a := by
  rw [fractionDualHom433, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

/-- Extend a derivation with values in a fraction field to that actual
fraction field. -/
def derivationFractionField433 (D : Derivation k A L) : Derivation k L L := by
  have hfst : (TrivSqZeroExt.fstHom k L L).toRingHom.comp (fractionDualHom433 D).toRingHom =
      RingHom.id L := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    apply RingHom.ext
    intro a
    change (fractionDualHom433 D (algebraMap A L a)).fst = algebraMap A L a
    rw [fractionDualHom433_algebraMap]
    rfl
  exact derivationOfDualHom433 (fractionDualHom433 D) fun x => DFunLike.congr_fun hfst x

@[simp] theorem derivationFractionField433_algebraMap (D : Derivation k A L) (a : A) :
    derivationFractionField433 D (algebraMap A L a) = D a := by
  change (fractionDualHom433 D (algebraMap A L a)).snd = D a
  rw [fractionDualHom433_algebraMap]
  rfl

end FractionField

#print axioms derivationIdealQuotient433_mk
#print axioms derivationFractionField433_algebraMap

end LiftingCharZero.PadicFixedDeterminant
