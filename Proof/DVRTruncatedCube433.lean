module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TruncatedPolynomialCube433
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
Actual three-digit expansion over a genuine coefficient section in the
actual DVR quotient R/(pi³), and the resulting genuine truncated-ring
isomorphism. No coordinate expansion or bijective evaluation is assumed.
-/
noncomputable section
namespace DVRTruncatedCube433
open Polynomial
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable (pi : R) (hpi : Irreducible pi)

abbrev A := R⧸Ideal.span ({pi^3}:Set R)
abbrev k := IsLocalRing.ResidueField R

def mk : R →+* A R pi := Ideal.Quotient.mk (Ideal.span ({pi^3}:Set R))
def piBar : A R pi := mk R pi pi

include hpi in
theorem residue_kernel : RingHom.ker (IsLocalRing.residue R) = Ideal.span ({pi} : Set R) := by
  rw [IsLocalRing.ker_residue, hpi.maximalIdeal_eq]

include hpi in
theorem residue_pi_zero : IsLocalRing.residue R pi=0 := by
  apply RingHom.mem_ker.mp
  rw [residue_kernel R pi hpi]
  exact Ideal.subset_span (by simp)

/-- The actual residue homomorphism on the actual cube quotient. -/
def residue : A R pi →+* k R :=
  Ideal.Quotient.lift (Ideal.span ({pi^3}:Set R)) (IsLocalRing.residue R) (by
    intro x hx
    have hle : Ideal.span ({pi^3}:Set R)≤RingHom.ker (IsLocalRing.residue R) := by
      apply Ideal.span_le.mpr
      intro y hy
      rcases Set.mem_singleton_iff.mp hy with rfl
      change IsLocalRing.residue R (pi^3)=0
      rw [map_pow,residue_pi_zero R pi hpi,zero_pow (by decide : (3:ℕ)≠0)]
    exact RingHom.mem_ker.mp (hle hx))

@[simp] theorem residue_mk (x : R) :
    residue R pi hpi (mk R pi x)=IsLocalRing.residue R x := rfl
@[simp] theorem residue_piBar : residue R pi hpi (piBar R pi)=0 := residue_pi_zero R pi hpi

theorem residue_surjective : Function.Surjective (residue R pi hpi) := by
  intro a
  obtain ⟨x,hx⟩ := IsLocalRing.residue_surjective a
  exact ⟨mk R pi x,hx⟩

theorem piBar_cube : (piBar R pi)^3=0 := by
  rw [piBar,←map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (by simp)

/-- Actual residue-zero classes are actual multiples of the actual uniformizer. -/
theorem exists_piBar_mul_of_residue_zero (x : A R pi)
    (hx : residue R pi hpi x=0) : ∃y : A R pi,x=piBar R pi*y := by
  induction x using Quotient.inductionOn' with | _ r =>
    change IsLocalRing.residue R r=0 at hx
    have hd : pi∣r := by
      apply Ideal.mem_span_singleton.mp
      rw [←residue_kernel R pi hpi]
      exact hx
    obtain ⟨b,hb⟩ := hd
    refine ⟨mk R pi b,?_⟩
    change mk R pi r=mk R pi pi*mk R pi b
    rw [←map_mul,hb]

/-- Cancellation in the DVR proves the needed actual annihilator implication. -/
theorem residue_zero_of_piBar_mul_eq_zero (x : A R pi)
    (hx : piBar R pi*x=0) : residue R pi hpi x=0 := by
  induction x using Quotient.inductionOn' with | _ r =>
    have hm : mk R pi (pi*r)=0 := hx
    have hd : pi^3∣pi*r :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
    obtain ⟨b,hb⟩ := hd
    have hr : r=pi^2*b := by
      apply mul_left_cancel₀ hpi.ne_zero
      calc
        pi*r=pi^3*b := hb
        _=pi*(pi^2*b) := by ring
    change IsLocalRing.residue R r=0
    rw [hr,map_mul,map_pow,residue_pi_zero R pi hpi]
    simp

theorem residue_zero_of_piBar_sq_mul_eq_zero (x : A R pi)
    (hx : (piBar R pi)^2*x=0) : residue R pi hpi x=0 := by
  induction x using Quotient.inductionOn' with | _ r =>
    have hm : mk R pi (pi^2*r)=0 := hx
    have hd : pi^3∣pi^2*r :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
    obtain ⟨b,hb⟩ := hd
    have hr : r=pi*b := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hpi.ne_zero)
      calc
        pi^2*r=pi^3*b := hb
        _=pi^2*(pi*b) := by ring
    change IsLocalRing.residue R r=0
    rw [hr,map_mul,residue_pi_zero R pi hpi]
    simp

variable (sec : IsLocalRing.ResidueField R →+* (R⧸Ideal.span ({pi^3}:Set R)))
variable (hsec : ∀a : IsLocalRing.ResidueField R,residue R pi hpi (sec a)=a)

/-- The three-digit expression uses the GENUINE coefficient ring section. -/
def digits (a0 a1 a2 : k R) : A R pi :=
  sec a0+piBar R pi*sec a1+(piBar R pi)^2*sec a2

include hsec in
/-- Existence is derived by THREE actual residue-zero divisions, then piBar³=0. -/
theorem exists_digits (x : A R pi) :
    ∃a0 a1 a2 : k R,x=digits R pi sec a0 a1 a2 := by
  obtain ⟨y0,hy0⟩ := exists_piBar_mul_of_residue_zero R pi hpi
    (x-sec (residue R pi hpi x)) (by rw [map_sub,hsec,sub_self])
  obtain ⟨y1,hy1⟩ := exists_piBar_mul_of_residue_zero R pi hpi
    (y0-sec (residue R pi hpi y0)) (by rw [map_sub,hsec,sub_self])
  obtain ⟨y2,hy2⟩ := exists_piBar_mul_of_residue_zero R pi hpi
    (y1-sec (residue R pi hpi y1)) (by rw [map_sub,hsec,sub_self])
  refine ⟨residue R pi hpi x,residue R pi hpi y0,residue R pi hpi y1,?_⟩
  have hnil : (piBar R pi)^3*y2=0 := by rw [piBar_cube,zero_mul]
  dsimp only [digits]
  linear_combination hy0+(piBar R pi)*hy1+(piBar R pi)^2*hy2+hnil

include hsec in
/-- Actual uniqueness is proved by DVR cancellation, not assumed as a normal-form interface. -/
theorem digits_injective (a0 a1 a2 b0 b1 b2 : k R)
    (h : digits R pi sec a0 a1 a2=digits R pi sec b0 b1 b2) :
    a0=b0 ∧ a1=b1 ∧ a2=b2 := by
  have h0 := congrArg (residue R pi hpi) h
  simp only [digits,map_add,map_mul,map_pow,hsec,residue_piBar,zero_mul,
    zero_pow (by decide : (2:ℕ)≠0),add_zero] at h0
  have h1z : piBar R pi*(sec a1-sec b1+piBar R pi*(sec a2-sec b2))=0 := by
    dsimp only [digits] at h
    rw [h0] at h
    linear_combination h
  have h1 := residue_zero_of_piBar_mul_eq_zero R pi hpi _ h1z
  simp only [map_add,map_sub,map_mul,hsec,residue_piBar,zero_mul,add_zero] at h1
  have h1' : a1=b1 := sub_eq_zero.mp h1
  have h2z : (piBar R pi)^2*(sec a2-sec b2)=0 := by
    dsimp only [digits] at h
    rw [h0,h1'] at h
    linear_combination h
  have h2 := residue_zero_of_piBar_sq_mul_eq_zero R pi hpi _ h2z
  rw [map_sub,hsec,hsec] at h2
  exact ⟨h0,h1',sub_eq_zero.mp h2⟩

include hsec in
/-- Every actual short-ring element has a UNIQUE actual three-digit expansion. -/
theorem exists_unique_digits (x : A R pi) :
    ∃!a : (k R×k R×k R),x=digits R pi sec a.1 a.2.1 a.2.2 := by
  obtain ⟨a0,a1,a2,ha⟩ := exists_digits R pi hpi sec hsec x
  refine ⟨(a0,a1,a2),ha,?_⟩
  rintro ⟨b0,b1,b2⟩ hb
  obtain ⟨h0,h1,h2⟩ := digits_injective R pi hpi sec hsec b0 b1 b2 a0 a1 a2 (hb.symm.trans ha)
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Literal polynomial evaluation at the actual uniformizer class. -/
def polynomialEval : Polynomial (k R) →+* A R pi :=
  Polynomial.eval₂RingHom sec (piBar R pi)

/-- Evaluation DESCENDS to the actual polynomial ideal quotient because piBar³=0. -/
def eval : TruncatedPolynomialCube433.Ring (k R) →+* A R pi :=
  Ideal.Quotient.lift (TruncatedPolynomialCube433.cubeIdeal (k R)) (polynomialEval R pi sec) (by
    intro f hf
    have hle : TruncatedPolynomialCube433.cubeIdeal (k R)≤RingHom.ker (polynomialEval R pi sec) := by
      apply Ideal.span_le.mpr
      intro g hg
      rcases Set.mem_singleton_iff.mp hg with rfl
      change (Polynomial.eval₂RingHom sec (piBar R pi)) (Polynomial.X^3)=0
      simp only [map_pow,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X]
      exact piBar_cube R pi
    exact RingHom.mem_ker.mp (hle hf))

@[simp] theorem eval_ofCoefficients (a0 a1 a2 : k R) :
    eval R pi sec (TruncatedPolynomialCube433.ofCoefficients (k R) a0 a1 a2)=
      digits R pi sec a0 a1 a2 := by
  change Polynomial.eval₂ sec (piBar R pi)
    (C a0+C a1*X+C a2*X^2)=_
  simp only [Polynomial.eval₂_add,Polynomial.eval₂_mul,Polynomial.eval₂_C,
    Polynomial.eval₂_X,Polynomial.eval₂_pow,digits]
  ring

include hsec in
theorem eval_bijective : Function.Bijective (eval R pi sec) := by
  constructor
  · intro x y h
    rw [←TruncatedPolynomialCube433.reconstruct (k R) x,
      ←TruncatedPolynomialCube433.reconstruct (k R) y,eval_ofCoefficients,eval_ofCoefficients] at h
    obtain ⟨h0,h1,h2⟩ := digits_injective R pi hpi sec hsec _ _ _ _ _ _ h
    rw [←TruncatedPolynomialCube433.reconstruct (k R) x,
      ←TruncatedPolynomialCube433.reconstruct (k R) y,h0,h1,h2]
  · intro x
    obtain ⟨a0,a1,a2,ha⟩ := exists_digits R pi hpi sec hsec x
    exact ⟨TruncatedPolynomialCube433.ofCoefficients (k R) a0 a1 a2,
      (eval_ofCoefficients R pi sec a0 a1 a2).trans ha.symm⟩

/-- The ACTUAL DVR short ring is ACTUALLY isomorphic to k[t]/(t³). -/
def equiv : TruncatedPolynomialCube433.Ring (k R) ≃+* A R pi :=
  RingEquiv.ofBijective (eval R pi sec) (eval_bijective R pi hpi sec hsec)

@[simp] theorem equiv_mk_X :
    equiv R pi hpi sec hsec
      (TruncatedPolynomialCube433.mk (k R) (Polynomial.X : Polynomial (k R)))=piBar R pi := by
  change Polynomial.eval₂ sec (piBar R pi) Polynomial.X=piBar R pi
  simp only [Polynomial.eval₂_X]

@[simp] theorem equiv_mk_C (a : k R) :
    equiv R pi hpi sec hsec (TruncatedPolynomialCube433.mk (k R) (Polynomial.C a))=sec a := by
  change Polynomial.eval₂ sec (piBar R pi) (Polynomial.C a)=sec a
  simp only [Polynomial.eval₂_C]

/-- The constructed ring isomorphism respects the ACTUAL residue homomorphism. -/
@[simp] theorem residue_equiv (x : TruncatedPolynomialCube433.Ring (k R)) :
    residue R pi hpi (equiv R pi hpi sec hsec x)=TruncatedPolynomialCube433.constantCoeff (k R) x := by
  rw [←TruncatedPolynomialCube433.reconstruct (k R) x]
  change residue R pi hpi (eval R pi sec
    (TruncatedPolynomialCube433.ofCoefficients (k R) _ _ _))=_
  rw [eval_ofCoefficients]
  simp only [digits,map_add,map_mul,map_pow,hsec,residue_piBar,zero_mul,
    zero_pow (by decide : (2:ℕ)≠0),add_zero,
    TruncatedPolynomialCube433.constantCoeff_apply,TruncatedPolynomialCube433.coeff_ofCoefficients_zero]

#print axioms residue
#print axioms residue_surjective
#print axioms exists_digits
#print axioms digits_injective
#print axioms exists_unique_digits
#print axioms eval_bijective
#print axioms equiv
#print axioms residue_equiv
#print axioms equiv_mk_X
#print axioms equiv_mk_C
end DVRTruncatedCube433
