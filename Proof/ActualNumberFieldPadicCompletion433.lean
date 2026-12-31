module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section


noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace LiftingAudit

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]

/-- The actual map on finite-place completions, using the continuous
extension of the original map of number fields. -/
def numberFieldAdicCompletionMap433 : v.adicCompletion K →+* w.adicCompletion L :=
  (adicCompletion.equiv L w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom
      (algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation L)))
      (uniformContinuous_algebraMap_liesOver K L v w).continuous).comp
      (adicCompletion.equiv K v).toRingHom)

theorem numberFieldAdicCompletionMap_continuous433 :
    Continuous (numberFieldAdicCompletionMap433 v w) :=
  (adicCompletion.continuous_ofCompletion L w).comp
    (UniformSpace.Completion.continuous_map.comp (adicCompletion.continuous_toCompletion K v))

theorem numberFieldAdicCompletionMap_algebraMap433 (a : K) :
    numberFieldAdicCompletionMap433 v w (algebraMap K (v.adicCompletion K) a) =
      algebraMap L (w.adicCompletion L) (algebraMap K L a) := by
  apply adicCompletion.ext
  change UniformSpace.Completion.mapRingHom _
    (uniformContinuous_algebraMap_liesOver K L v w).continuous
    ((algebraMap K (WithVal (v.valuation K)) a : WithVal (v.valuation K)) :
      UniformSpace.Completion (WithVal (v.valuation K))) = _
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

/-- Scalar extension to the actual finite-place completions is finite
for the canonical map. -/
theorem numberFieldAdicCompletionMap_finite433 :
    letI : Algebra (v.adicCompletion K) (w.adicCompletion L) :=
      (numberFieldAdicCompletionMap433 v w).toAlgebra
    Module.Finite (v.adicCompletion K) (w.adicCompletion L) := by
  let : Algebra (v.adicCompletion K) (w.adicCompletion L) :=
    (numberFieldAdicCompletionMap433 v w).toAlgebra
  let : IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      change _ = numberFieldAdicCompletionMap433 v w (algebraMap K (v.adicCompletion K) x)
      rw [numberFieldAdicCompletionMap_algebraMap433, IsScalarTower.algebraMap_apply K L]
  let : ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) :=
    continuousSMul_of_algebraMap _ _ (numberFieldAdicCompletionMap_continuous433 v w)
  infer_instance

section RationalPlace

variable {N : Type*} [Field N] [NumberField N]
variable (z : HeightOneSpectrum (𝓞 N))

/-- The rational prime below the actual finite place of a number field. -/
def numberFieldCompletionRationalPrime433 : Nat.Primes :=
  Rat.HeightOneSpectrum.primesEquiv (z.under (𝓞 ℚ))

/-- The actual completion of a number field at a finite place is a finite
extension of the actual p-adic field at the rational prime below it. -/
theorem actualNumberFieldCompletion_finitePadic433 :
    let p := numberFieldCompletionRationalPrime433 z
    letI : Fact p.1.Prime := ⟨p.2⟩
    ∃ A : Algebra ℚ_[p] (z.adicCompletion N),
      letI := A
      Module.Finite ℚ_[p] (z.adicCompletion N) := by
  let v := z.under (𝓞 ℚ)
  let : z.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let p := numberFieldCompletionRationalPrime433 z
  let : Fact p.1.Prime := ⟨p.2⟩
  let Q := v.adicCompletion ℚ
  let F := z.adicCompletion N
  let e : Q ≃+* ℚ_[p] := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toRingEquiv
  let m := numberFieldAdicCompletionMap433 v z
  let : Algebra Q F := m.toAlgebra
  let : Algebra Q ℚ_[p] := e.toRingHom.toAlgebra
  let A : Algebra ℚ_[p] F := (m.comp e.symm.toRingHom).toAlgebra
  let : Algebra ℚ_[p] F := A
  let : IsScalarTower Q ℚ_[p] F := IsScalarTower.of_algebraMap_eq fun x => by
    change m x = m (e.symm (e x))
    rw [e.symm_apply_apply]
  let : Module.Finite Q F := numberFieldAdicCompletionMap_finite433 v z
  exact ⟨A, Module.Finite.of_restrictScalars_finite Q ℚ_[p] F⟩

end RationalPlace

#print axioms numberFieldAdicCompletionMap433
#print axioms numberFieldAdicCompletionMap_algebraMap433
#print axioms numberFieldAdicCompletionMap_finite433
#print axioms actualNumberFieldCompletion_finitePadic433

end LiftingAudit
