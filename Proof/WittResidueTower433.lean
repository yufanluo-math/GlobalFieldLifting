module

public import FiniteWittFractionExtension
public import WittSpectralCoefficients433
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section


noncomputable section

namespace LiftingAudit

universe u v w

variable (p : ℕ) [Fact p.Prime]
variable {k : Type u} {l : Type v} [Field k] [Field l] [CharP k p] [CharP l p]
variable (j : k →+* l)

variable {m : Type*} [Field m] [CharP m p]

/-- Composition of the actual residue-field inclusions agrees with
composition of the induced maps of the actual Witt fraction fields. -/
theorem wittFractionMap_comp433 (i : l →+* m) :
    wittFractionMap p (i.comp j) = (wittFractionMap p i).comp (wittFractionMap p j) := by
  apply IsFractionRing.ringHom_ext (A := WittVector p k)
  intro r
  simp only [RingHom.comp_apply, wittFractionMap_algebraMap]
  congr 1

variable (E : Type w) [Field E] [Algebra (wittBaseField p l) E]

/-- Restrict the algebra on the actual target field through its chosen
larger Witt fraction field, keeping the target's actual field operations. -/
@[instance_reducible]
def wittResidueRestrictedAlgebra433 : Algebra (wittBaseField p k) E :=
  ((algebraMap (wittBaseField p l) E).comp (wittFractionMap p j)).toAlgebra

/-- Restriction of the actual coefficient algebra along a composite equals
successive restriction along the two Witt fraction-field maps. -/
theorem wittResidueRestrictedAlgebra_comp433 (i : l →+* m)
    (F : Type*) [Field F] [Algebra (wittBaseField p m) F] :
    let iterated : Algebra (wittBaseField p k) F :=
      letI := wittResidueRestrictedAlgebra433 p i F
      wittResidueRestrictedAlgebra433 p j F
    wittResidueRestrictedAlgebra433 p (i.comp j) F = iterated := by
  apply Algebra.algebra_ext
  intro x
  change algebraMap (wittBaseField p m) F (wittFractionMap p (i.comp j) x) =
    algebraMap (wittBaseField p m) F (wittFractionMap p i (wittFractionMap p j x))
  rw [wittFractionMap_comp433, RingHom.comp_apply]

variable [Finite l]

/-- A finite extension of the enlarged Witt fraction field is a finite
extension of the original Witt fraction field, via the actual maps. -/
theorem wittResidueRestricted_finite433 [Module.Finite (wittBaseField p l) E] :
    letI := wittResidueRestrictedAlgebra433 p j E
    Module.Finite (wittBaseField p k) E := by
  let K := wittBaseField p k
  let L := wittBaseField p l
  let : Algebra K L := (wittFractionMap p j).toAlgebra
  let : Algebra K E := wittResidueRestrictedAlgebra433 p j E
  let : IsScalarTower K L E := IsScalarTower.of_algebraMap_eq' rfl
  let : Finite k := Finite.of_injective j j.injective
  let : PerfectRing k p :=
    PerfectRing.ofSurjective k p (Finite.surjective_of_injective (frobenius_inj k p))
  let : PerfectRing l p :=
    PerfectRing.ofSurjective l p (Finite.surjective_of_injective (frobenius_inj l p))
  let : Module.Finite K L := finiteWittFractionExtension p j
  exact Module.Finite.trans L E

omit [CharP k p] [Finite l] in
/-- The two actual coefficient maps into the same field commute with
restriction along the residue-field embedding. -/
theorem wittResidueRestricted_algebraMap433 (r : WittVector p k) :
    letI := wittResidueRestrictedAlgebra433 p j E
    letI := wittAlgebraOfExtension p k E
    letI := wittAlgebraOfExtension p l E
    algebraMap (WittVector p k) E r =
      algebraMap (WittVector p l) E (WittVector.map j r) := by
  change algebraMap (wittBaseField p l) E
    (wittFractionMap p j (algebraMap (WittVector p k) (wittBaseField p k) r)) =
    algebraMap (wittBaseField p l) E
      (algebraMap (WittVector p l) (wittBaseField p l) (WittVector.map j r))
  rw [wittFractionMap_algebraMap]

/-- A finite enlargement of the residue-field coefficients preserves
the actual integral elements of the same extension field. -/
def wittResidueRestricted_integerEquiv433 :
    letI := wittResidueRestrictedAlgebra433 p j E
    wittCoefficientIntegers p k E ≃+* wittCoefficientIntegers p l E := by
  let W := WittVector p k
  let W' := WittVector p l
  let : Algebra (wittBaseField p k) E := wittResidueRestrictedAlgebra433 p j E
  let : Algebra W E := wittAlgebraOfExtension p k E
  let : Algebra W' E := wittAlgebraOfExtension p l E
  let : Algebra W W' := (WittVector.map j).toAlgebra
  let : IsScalarTower W W' E :=
    IsScalarTower.of_algebraMap_eq (wittResidueRestricted_algebraMap433 p j E)
  let : Finite k := Finite.of_injective j j.injective
  let : PerfectRing k p :=
    PerfectRing.ofSurjective k p (Finite.surjective_of_injective (frobenius_inj k p))
  let : PerfectRing l p :=
    PerfectRing.ofSurjective l p (Finite.surjective_of_injective (frobenius_inj l p))
  let : Module.Finite W W' := finiteWittResidueExtension p j
  let O := ↥(integralClosure W E)
  let O' := ↥(integralClosure W' E)
  change O ≃+* O'
  exact {
    toFun := fun x => ⟨x, x.2.tower_top⟩
    invFun := fun x => ⟨x, isIntegral_trans (R := W) (x : E) x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

/-- The actual integral coefficient inclusion into a Witt coefficient object. -/
def wittIntoCoefficientIntegers433
    (q : ℕ) [Fact q.Prime] (a : Type*) [Field a] [CharP a q]
    (F : Type*) [Field F] [Algebra (wittBaseField q a) F] :
    WittVector q a →+* wittCoefficientIntegers q a F := by
  let : Algebra (WittVector q a) F := wittAlgebraOfExtension q a F
  exact algebraMap (WittVector q a) ↥(integralClosure (WittVector q a) F)

theorem wittResidueRestricted_integerMap433 (r : WittVector p k) :
    letI := wittResidueRestrictedAlgebra433 p j E
    wittResidueRestricted_integerEquiv433 p j E (wittIntoCoefficientIntegers433 p k E r) =
      wittIntoCoefficientIntegers433 p l E (WittVector.map j r) := by
  let : Algebra (wittBaseField p k) E := wittResidueRestrictedAlgebra433 p j E
  apply Subtype.ext
  exact wittResidueRestricted_algebraMap433 p j E r

/-- On the actual residue fields, the induced residue isomorphism identifies
restriction of Witt coefficients with the prescribed residue-field map. -/
theorem wittResidueRestricted_residueDiagram433 :
    letI := wittResidueRestrictedAlgebra433 p j E
    ∀ [IsLocalRing (wittCoefficientIntegers p k E)] [IsLocalRing (wittCoefficientIntegers p l E)]
      (a : k →+* IsLocalRing.ResidueField (wittCoefficientIntegers p k E))
      (b : l →+* IsLocalRing.ResidueField (wittCoefficientIntegers p l E)),
    (IsLocalRing.residue _).comp (wittIntoCoefficientIntegers433 p k E) =
      a.comp (WittVector.constantCoeff (p := p)) →
    (IsLocalRing.residue _).comp (wittIntoCoefficientIntegers433 p l E) =
      b.comp (WittVector.constantCoeff (p := p)) →
    (IsLocalRing.ResidueField.mapEquiv (wittResidueRestricted_integerEquiv433 p j E)).toRingHom.comp a =
      b.comp j := by
  let : Algebra (wittBaseField p k) E := wittResidueRestrictedAlgebra433 p j E
  intro _ _ a b ha hb
  let e := wittResidueRestricted_integerEquiv433 p j E
  apply RingHom.ext
  intro y
  let r : WittVector p k := WittVector.teichmuller p y
  have h0 : WittVector.constantCoeff (p := p) r = y := WittVector.teichmuller_coeff_zero p y
  have h1 : WittVector.constantCoeff (p := p) (WittVector.map j r) = j y :=
    (WittVector.map_coeff j r 0).trans (congrArg j h0)
  have ha0 := DFunLike.congr_fun ha r
  have hb0 := DFunLike.congr_fun hb (WittVector.map j r)
  simp only [RingHom.comp_apply, h0] at ha0
  simp only [RingHom.comp_apply, h1] at hb0
  change IsLocalRing.ResidueField.map (e : _ →+* _) (a y) = b (j y)
  rw [← ha0, IsLocalRing.ResidueField.map_residue]
  have he : e (wittIntoCoefficientIntegers433 p k E r) =
      wittIntoCoefficientIntegers433 p l E (WittVector.map j r) :=
    wittResidueRestricted_integerMap433 p j E r
  change IsLocalRing.residue _ (e (wittIntoCoefficientIntegers433 p k E r)) = b (j y)
  rw [he, hb0]

/-- The same comparison identifies the actual maximal-ideal truncation
towers of the two choices of Witt coefficient base. -/
theorem wittResidueRestricted_map_maximalIdeal_pow433 :
    letI := wittResidueRestrictedAlgebra433 p j E
    ∀ [IsLocalRing (wittCoefficientIntegers p k E)] [IsLocalRing (wittCoefficientIntegers p l E)]
      (n : ℕ),
    (IsLocalRing.maximalIdeal (wittCoefficientIntegers p k E) ^ n).map
      (wittResidueRestricted_integerEquiv433 p j E) =
      IsLocalRing.maximalIdeal (wittCoefficientIntegers p l E) ^ n := by
  let : Algebra (wittBaseField p k) E := wittResidueRestrictedAlgebra433 p j E
  intro _ _ n
  rw [Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal]

include j in
/-- A finite coefficient field obtained after extending the residue field
also supplies a compatible Witt coefficient object over the original residue field. -/
theorem wittResidueRestricted_compatibleCoefficients433
    [CharZero E] [Module.Finite (wittBaseField p l) E] :
    ∃ C : WittLiftCoefficients.{u,w} p k, C.field = E ∧ C.compatibleResidue p k := by
  let : Finite k := Finite.of_injective j j.injective
  let : Algebra (wittBaseField p k) E := wittResidueRestrictedAlgebra433 p j E
  let : Module.Finite (wittBaseField p k) E := wittResidueRestricted_finite433 p j E
  exact wittFiniteExtension_compatibleLiftCoefficients433 p k E

#print axioms wittFractionMap_comp433
#print axioms wittResidueRestrictedAlgebra_comp433
#print axioms wittResidueRestricted_finite433
#print axioms wittResidueRestricted_algebraMap433
#print axioms wittResidueRestricted_integerEquiv433
#print axioms wittResidueRestricted_integerMap433
#print axioms wittResidueRestricted_residueDiagram433
#print axioms wittResidueRestricted_map_maximalIdeal_pow433
#print axioms wittResidueRestricted_compatibleCoefficients433

end LiftingAudit
