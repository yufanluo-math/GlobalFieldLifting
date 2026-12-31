module

public import SpectralWittOrderFollowsTheChosenEmbedding433

@[expose] public section


noncomputable section

namespace LiftingAudit

open IsLocalRing LiftingCharZero.PadicFixedDeterminant

set_option Elab.async false
set_option quotPrecheck false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2400000

variable (p : ℕ) [Fact p.Prime] (k A : Type) [Field k] [Finite k] [CharP k p]
  [Field A] [IsAlgClosed A] [Algebra (wittBaseField p k) A]
local notation "W" => WittVector p k
local notation "Q" => wittBaseField p k
local instance : Algebra W A := wittAlgebraOfExtension p k A
local notation "order[" z "]" => shiftedCyclotomicCoefficientAlgebra433 W A z
local notation "ideal[" z "]" => Ideal.span ({shiftedCyclotomicCoordinate433 W A z} : Set order[z])

/-- The specified ambient primitive root is the image of a primitive
root in a finite field over the actual Witt fraction field. Both roots
generate the same shifted integral order in their respective fields. -/
theorem theChosenDeepRoot_hasItsFiniteWittSpectralField433
    (s : ℕ) (z : A) (root : IsPrimitiveRoot z (p ^ (s + 1))) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra Q E) (_ : Module.Finite Q E),
      ∃ (i : E →ₐ[Q] A) (ζ : E), i ζ = z ∧ IsPrimitiveRoot ζ (p ^ (s + 1)) ∧
        letI : Algebra W E := wittAlgebraOfExtension p k E
        integralClosure W E = Algebra.adjoin W ({ζ - 1} : Set E) := by
  obtain ⟨E, fieldE, charE, algE, finiteE, a, primitive, closure⟩ :=
    exists_actual_witt_cyclotomic_field433 p k s
  letI : Field E := fieldE
  letI : CharZero E := charE
  letI : Algebra Q E := algE
  letI : Module.Finite Q E := finiteE
  letI : Algebra W E := wittAlgebraOfExtension p k E
  let i : E →ₐ[Q] A := IsAlgClosed.lift
  let ζ₀ : E := a + 1
  letI : NeZero (p ^ (s + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have primitiveImage : IsPrimitiveRoot (i ζ₀) (p ^ (s + 1)) :=
    primitive.map_of_injective i.injective
  obtain ⟨m, _, powImage⟩ := primitiveImage.eq_pow_of_pow_eq_one root.pow_eq_one
  let ζ := ζ₀ ^ m
  have image : i ζ = z := (map_pow i ζ₀ m).trans powImage
  have primitiveζ : IsPrimitiveRoot ζ (p ^ (s + 1)) :=
    (image.symm ▸ root).of_map_of_injective i.injective
  obtain ⟨n, _, powOriginal⟩ := primitiveζ.eq_pow_of_pow_eq_one primitive.pow_eq_one
  have adjoinLE (x y : E) (r : ℕ) (same : x ^ r = y) :
      Algebra.adjoin W ({y - 1} : Set E) ≤ Algebra.adjoin W ({x - 1} : Set E) := by
    obtain ⟨f, reads, _⟩ := shiftedCyclotomicCoefficientInclusion433 W E y x r same
    intro t ht
    have h := (f ⟨t, ht⟩).property
    rwa [reads] at h
  have orders : Algebra.adjoin W ({ζ - 1} : Set E) = Algebra.adjoin W ({ζ₀ - 1} : Set E) :=
    le_antisymm (adjoinLE ζ₀ ζ m rfl) (adjoinLE ζ ζ₀ n powOriginal)
  have generated₀ : integralClosure W E = Algebra.adjoin W ({ζ₀ - 1} : Set E) := by
    simpa only [ζ₀, add_sub_cancel_right] using closure
  exact ⟨E, fieldE, charE, algE, finiteE, i, ζ, image, primitiveζ, generated₀.trans orders.symm⟩

/-- The spectral unit ball is identified with the adic order of the
specified deep ambient root, using its own finite spectral embedding. -/
theorem theChosenDeepRoot_hasItsFiniteWittSpectralOrder433
    (s : ℕ) (z : A) (root : IsPrimitiveRoot z (p ^ (s + 1))) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra Q E) (_ : Module.Finite Q E),
      ∃ (i : E →ₐ[Q] A) (ζ : E), i ζ = z ∧ IsPrimitiveRoot ζ (p ^ (s + 1)) ∧
        (letI : Algebra W E := wittAlgebraOfExtension p k E;
          integralClosure W E = Algebra.adjoin W ({ζ - 1} : Set E)) ∧
        letI : TopologicalSpace order[z] := (ideal[z]).adicTopology
        let O := ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p k E)
        ∃ dvr : IsDiscreteValuationRing order[z], letI := dvr;
          ∃ (er : ResidueField order[z] ≃+* k) (e : O ≃+* order[z]),
            Continuous e ∧ (∀ x : O, (e x : A) = i (show E from x.val)) ∧
            ∀ w : W, e (wittFiniteExtension_integerMap433 p k E w) = algebraMap W order[z] w ∧
              er (residue order[z] (algebraMap W order[z] w)) = WittVector.constantCoeff w := by
  obtain ⟨E, fieldE, charE, algE, finiteE, i, ζ, image, primitive, generated⟩ :=
    theChosenDeepRoot_hasItsFiniteWittSpectralField433 p k A s z root
  letI : Field E := fieldE
  letI : CharZero E := charE
  letI : Algebra Q E := algE
  letI : Module.Finite Q E := finiteE
  refine ⟨E, fieldE, charE, algE, finiteE, i, ζ, image, primitive, generated, ?_⟩
  exact image ▸ (spectralWittOrder_followsTheChosenEmbedding433 p k E A i s ζ primitive generated).2

#print axioms theChosenDeepRoot_hasItsFiniteWittSpectralField433
#print axioms theChosenDeepRoot_hasItsFiniteWittSpectralOrder433

end LiftingAudit
