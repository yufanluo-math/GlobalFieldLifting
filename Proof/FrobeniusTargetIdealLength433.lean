module

public import FormalFrobeniusBasis433
public import RegularSequencePowerLength433
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section


/-! Transport the ideal extended along the absolute Frobenius and measure
the quotient over the underlying target ring. -/

noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open IsLocalRing RingTheory.Sequence

variable {T : Type*} [CommRing T] {p : ℕ}

/-- Transporting an ideal across the underlying ring equivalence preserves
the length of its quotient over that ring. -/
theorem frobeniusTarget_quotient_length433 (I : Ideal (FrobeniusTarget433 T p)) :
    Module.length (FrobeniusTarget433 T p) (FrobeniusTarget433 T p ⧸ I) =
      Module.length T (T ⧸ I.map (frobeniusTargetEquiv433 T p).toRingHom) := by
  let e := frobeniusTargetEquiv433 T p
  let J := I.map e.toRingHom
  let q := Ideal.quotientEquiv I J e rfl
  let f : (FrobeniusTarget433 T p ⧸ I) →ₛₗ[e.toRingHom] (T ⧸ J) :=
    { toFun := q
      map_add' := map_add q
      map_smul' := by
        intro r x
        change q (Ideal.Quotient.mk I r * x) = Ideal.Quotient.mk J (e r) * q x
        exact (map_mul q _ _).trans
          (congrArg (fun y => y * q x) (Ideal.quotientEquiv_mk I J e rfl r)) }
  let : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f q.bijective)]

variable [ExpChar T p]

/-- The extension of a finitely generated ideal along the Frobenius scalar
map has the actual `p`-th powers of the specified list as generators. -/
theorem frobeniusTarget_map_ofList433 (rs : List T) :
    ((Ideal.ofList rs).map (algebraMap T (FrobeniusTarget433 T p))).map
      (frobeniusTargetEquiv433 T p).toRingHom = Ideal.ofList (rs.map (fun r => r ^ p)) := by
  have h : (frobeniusTargetEquiv433 T p).toRingHom.comp
      (algebraMap T (FrobeniusTarget433 T p)) = frobenius T p :=
    RingHom.ext fun _ => rfl
  rw [Ideal.map_map, h, Ideal.map_ofList]
  rfl

/-- Length over the target ring of the quotient by the extended source
maximal ideal. -/
theorem frobeniusTarget_length_mapped_maximalIdeal433 [IsLocalRing T] [IsNoetherianRing T]
    (rs : List T) (hr : IsRegular T rs) (hmax : Ideal.ofList rs = maximalIdeal T) :
    Module.length (FrobeniusTarget433 T p)
      (FrobeniusTarget433 T p ⧸ (maximalIdeal T).map (algebraMap T (FrobeniusTarget433 T p))) =
        (p : ℕ∞) ^ rs.length := by
  rw [← hmax, frobeniusTarget_quotient_length433, frobeniusTarget_map_ofList433]
  exact length_quotient_regular_parameters_pow433 rs hr hmax p (expChar_ne_zero T p)

#print axioms frobeniusTarget_quotient_length433
#print axioms frobeniusTarget_map_ofList433
#print axioms frobeniusTarget_length_mapped_maximalIdeal433

end LiftingCharZero.PadicFixedDeterminant
