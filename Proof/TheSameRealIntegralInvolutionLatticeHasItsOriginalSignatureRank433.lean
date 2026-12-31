module

public import TheOriginalRealInvolutionLatticeHasItsIntegralCochainConditions433
public import TheOffSignMatrixBlockHasTwiceTheProductOfItsSignDimensions433
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Localization.Integer

@[expose] public section


noncomputable section

namespace LiftingAudit

open Matrix
open scoped nonZeroDivisors

set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

variable {O E I H : Type} [CommRing O] [IsDomain O] [Field E] [Algebra O E]
  [IsFractionRing O E] [Fintype I] [DecidableEq I] [Group H]

local notation "j" => algebraMap O E
local notation "eMap" => (algebraMap O E).mapMatrix
local notation "T" => principalTraceZero I O

private theorem realAnticommutation_iff_adjointNeg433 {R : Type} [CommRing R]
    (C : GL I R) (Y : Matrix I I R) :
    C.val * Y + Y * C.val = 0 ↔ C.val * Y * (C⁻¹).val = -Y := by
  have r : C.val * (C⁻¹).val = 1 := Units.mul_inv C
  have l : (C⁻¹).val * C.val = 1 := Units.inv_mul C
  constructor
  · intro zero
    calc
      _ = -(Y * C.val) * (C⁻¹).val := congrArg (· * (C⁻¹).val) (eq_neg_of_add_eq_zero_left zero)
      _ = _ := by rw [neg_mul, mul_assoc, r, mul_one]
  · intro n
    apply add_eq_zero_iff_eq_neg.mpr
    calc
      C.val * Y = C.val * Y * (C⁻¹).val * C.val := by rw [mul_assoc (C.val * Y), l, mul_one]
      _ = -(Y * C.val) := by rw [n, neg_mul]

private theorem realAnticommutingMatrix_traceZero433 (two : (2 : E) ≠ 0)
    (C : GL I E) (X : realAnticommutingMatrices433 C.val) : X.val.trace = 0 := by
  have h : C.val * X.val * (C⁻¹).val = -X.val :=
    (realAnticommutation_iff_adjointNeg433 C X.val).mp X.property
  have tr := congrArg Matrix.trace h
  rw [Matrix.trace_mul_cycle, show (C⁻¹).val * C.val = 1 from Units.inv_mul C,
    one_mul, Matrix.trace_neg] at tr
  have z : (2 : E) * X.val.trace = 0 := by
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr tr
  exact (mul_eq_zero.mp z).resolve_left two

/-- Evaluation at the actual complex conjugation followed by fraction-field
extension identifies the rank of the integral lattice of the checked
stationary family with the rank of the original rational anti-commutant. -/
theorem theSameRealIntegralInvolutionLattice_hasTheRationalAntiCommutantRank433
    (two : (2 : E) ≠ 0) (c : H) (different : c ≠ 1) (all : ∀ g : H, g = 1 ∨ g = c)
    (center : H →* GL I O) :
    Module.finrank O (integralRealInvolutionLattice433 c center) =
      Module.finrank E (realAnticommutingMatrices433 ((GeneralLinearGroup.map j) (center c)).val) := by
  classical
  let Z := integralRealInvolutionLattice433 c center
  let C := center c
  let Ce := (GeneralLinearGroup.map j) C
  let W := realAnticommutingMatrices433 Ce.val
  have jInj := IsFractionRing.injective O E
  have matrixInj : Function.Injective (eMap : Matrix I I O →+* Matrix I I E) := by
    intro X Y h
    exact Matrix.ext fun i l => jInj (congrArg (fun V : Matrix I I E => V i l) h)
  have crossIntegral (X : T) : traceZeroConjugation C X = -X ↔ C.val * X.val + X.val * C.val = 0 := by
    constructor
    · intro h
      exact (realAnticommutation_iff_adjointNeg433 C X.val).mpr (congrArg Subtype.val h)
    · intro h
      exact Subtype.ext ((realAnticommutation_iff_adjointNeg433 C X.val).mp h)
  have scalarMatrix (a : O) (M : Matrix I I O) : eMap (a • M) = a • eMap M := by
    apply Matrix.ext
    intro i l
    change j ((a • M) i l) = (a • eMap M) i l
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, Algebra.smul_def]
    exact map_mul j a (M i l)
  let read : Z →ₗ[O] W :=
    { toFun := fun z => ⟨eMap (z.val c).val, by
        change eMap C.val * eMap (z.val c).val + eMap (z.val c).val * eMap C.val = 0
        rw [← map_mul, ← map_mul, ← map_add, (crossIntegral (z.val c)).mp z.property.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (eMap) (x.val c).val (y.val c).val)
      map_smul' := fun a x => Subtype.ext (scalarMatrix a (x.val c).val) }
  have readInj : Function.Injective read := by
    intro x y h
    have atC : x.val c = y.val c := Subtype.ext (matrixInj (congrArg Subtype.val h))
    apply Subtype.ext
    funext g
    rcases all g with hg | hg
    · rw [hg, x.property.1, y.property.1]
    · exact (congrArg x.val hg).trans (atC.trans (congrArg y.val hg).symm)
  have : IsLocalizedModule O⁰ read := by
    constructor
    · intro a
      apply (Module.End.isUnit_iff _).mpr
      have aNonzero : j (a : O) ≠ 0 := by
        intro eq
        exact (mem_nonZeroDivisors_iff_ne_zero.mp a.property) (jInj (eq.trans (map_zero j).symm))
      have action : ((algebraMap O (Module.End O W) (a : O)) : W → W) =
          fun X => j (a : O) • X := by
        funext X
        rw [Module.algebraMap_end_apply, IsScalarTower.algebraMap_smul]
      rw [action]
      exact (isUnit_iff_ne_zero.mpr aNonzero).smul_bijective
    · intro X
      obtain ⟨a, entries⟩ := IsLocalization.exist_integer_multiples_of_finite O⁰
        (fun p : I × I => X.val p.1 p.2)
      choose integral reads using entries
      let M : Matrix I I O := Matrix.of fun i l => integral (i,l)
      have readM : eMap M = (a : O) • X.val := Matrix.ext fun i l => reads (i,l)
      have traceM : M.trace = 0 := by
        apply jInj
        rw [AddMonoidHom.map_trace, show M.map j = eMap M from rfl, readM, Matrix.trace_smul,
          realAnticommutingMatrix_traceZero433 two Ce X, smul_zero, map_zero]
      let m : T := ⟨M, traceM⟩
      have anti : traceZeroConjugation C m = -m := by
        apply (crossIntegral m).mpr
        apply matrixInj
        rw [map_add, map_mul, map_mul, map_zero]
        change Ce.val * eMap M + eMap M * Ce.val = 0
        rw [readM, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
          show Ce.val * X.val + X.val * Ce.val = 0 from X.property, smul_zero]
      let z : H → T := fun g => if g = c then m else 0
      have atC : z c = m := if_pos rfl
      have atOne : z 1 = 0 := if_neg different.symm
      have zmem : z ∈ Z := ⟨atOne, by rw [atC]; exact anti⟩
      refine ⟨(⟨z,zmem⟩,a), Subtype.ext ?_⟩
      change (a : O) • X.val = eMap (z c).val
      rw [atC]
      exact readM.symm
    · intro x y h
      exact ⟨1, by rw [readInj h]⟩
  have localizedRank : Module.finrank O W = Module.finrank O Z :=
    IsLocalizedModule.finrank_eq (M := ↥Z) (N := ↥W) O⁰ read le_rfl
  exact ((IsFractionRing.finrank_right_eq O E W).trans localizedRank).symm

/-- The rank `2ab` belongs to the very same integral cochain lattice and
reads the actual positive and negative eigenspace basis of the same lift. -/
theorem theSameRealIntegralInvolutionLattice_hasItsOriginalSignatureRank433
    (two : (2 : E) ≠ 0) (c : H) (different : c ≠ 1) (square : c * c = 1)
    (all : ∀ g : H, g = 1 ∨ g = c) (center : H →* GL I O) :
    let C := ((GeneralLinearGroup.map j) (center c)).val
    ∃ (b : Module.Basis I E (I → E)) (s : I → Bool),
      (∀ i, C.mulVecLin (b i) = (if s i then (1 : E) else -1) • b i) ∧
      Module.finrank O (integralRealInvolutionLattice433 c center) =
        2 * Fintype.card {i : I // s i = true} * Fintype.card {i : I // s i = false} := by
  have Csq : ((GeneralLinearGroup.map j) (center c)) * ((GeneralLinearGroup.map j) (center c)) = 1 := by
    rw [← map_mul, ← map_mul, square, map_one, map_one]
  let C := ((GeneralLinearGroup.map j) (center c)).val
  obtain ⟨b, s, hs, rank⟩ := theOriginalInvolution_antiCommutantHasItsSignDimension433 two C
    (congrArg Units.val Csq)
  exact ⟨b, s, hs, (theSameRealIntegralInvolutionLattice_hasTheRationalAntiCommutantRank433
    two c different all center).trans rank⟩

#print axioms theSameRealIntegralInvolutionLattice_hasTheRationalAntiCommutantRank433
#print axioms theSameRealIntegralInvolutionLattice_hasItsOriginalSignatureRank433

end LiftingAudit
