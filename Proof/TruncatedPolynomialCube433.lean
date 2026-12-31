module

public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Tactic.FinCases

@[expose] public section


/-!
The actual quotient R[t]/(t^3), with descended low coefficients.  Every
class is reconstructed uniquely from its three actual coefficients.
-/
noncomputable section
namespace TruncatedPolynomialCube433
open Polynomial
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable (R : Type*) [CommRing R]

def cubeIdeal : Ideal (Polynomial R) := Ideal.span {(Polynomial.X : Polynomial R)^3}
abbrev Ring := Polynomial R ⧸ cubeIdeal R

def mk : Polynomial R →+* Ring R := Ideal.Quotient.mk (cubeIdeal R)

/-- Low coefficients vanish on the actual ideal (t^3). -/
theorem coeff_eq_zero_of_mem (n : Fin 3) (f : Polynomial R) (hf : f∈cubeIdeal R) :
    f.coeff n=0 := by
  have hd : (Polynomial.X : Polynomial R)^3∣f := Ideal.mem_span_singleton.mp hf
  exact (Polynomial.X_pow_dvd_iff.mp hd) n n.isLt

/-- Actual coefficients descend to the actual ideal quotient, without a supplied normal form. -/
def coeff (n : Fin 3) : Ring R →+ R :=
  QuotientAddGroup.lift (cubeIdeal R).toAddSubgroup
    (Polynomial.lcoeff R n).toAddMonoidHom (coeff_eq_zero_of_mem R n)

@[simp] theorem coeff_mk (n : Fin 3) (f : Polynomial R) : coeff R n (mk R f)=f.coeff n := rfl

/-- Equality in the actual quotient is exactly equality of the three low coefficients. -/
theorem mk_eq_iff_coeff (f g : Polynomial R) :
    mk R f=mk R g ↔ ∀ n : Fin 3,f.coeff n=g.coeff n := by
  rw [mk,Ideal.Quotient.eq]
  change f-g∈Ideal.span {(Polynomial.X : Polynomial R)^3} ↔ _
  rw [Ideal.mem_span_singleton,Polynomial.X_pow_dvd_iff]
  constructor
  · intro h n
    exact sub_eq_zero.mp (by simpa only [Polynomial.coeff_sub] using h n n.isLt)
  · intro h n hn
    simpa only [Polynomial.coeff_sub,sub_eq_zero] using h ⟨n,hn⟩

@[ext] theorem ext {x y : Ring R} (h : ∀ n : Fin 3,coeff R n x=coeff R n y) : x=y := by
  induction x using Quotient.inductionOn' with | _ f =>
    induction y using Quotient.inductionOn' with | _ g =>
      exact (mk_eq_iff_coeff R f g).mpr h

/-- The actual degree<3 polynomial with prescribed coefficients. -/
def ofCoefficients (a b c : R) : Ring R :=
  mk R (C a+C b*X+C c*X^2)

@[simp] theorem coeff_ofCoefficients_zero (a b c : R) :
    coeff R 0 (ofCoefficients R a b c)=a := by
  change (C a+C b*X+C c*X^2).coeff _=_
  simp
@[simp] theorem coeff_ofCoefficients_one (a b c : R) :
    coeff R 1 (ofCoefficients R a b c)=b := by
  change (C a+C b*X+C c*X^2).coeff _=_
  simp
@[simp] theorem coeff_ofCoefficients_two (a b c : R) :
    coeff R 2 (ofCoefficients R a b c)=c := by
  change (C a+C b*X+C c*X^2).coeff _=_
  simp

/-- Every actual quotient class has this unique representative of degree less than three. -/
theorem reconstruct (x : Ring R) :
    ofCoefficients R (coeff R 0 x) (coeff R 1 x) (coeff R 2 x)=x := by
  apply ext R
  intro n
  fin_cases n <;> simp

def coefficientEquiv : Ring R ≃ R×R×R where
  toFun x := (coeff R 0 x,coeff R 1 x,coeff R 2 x)
  invFun x := ofCoefficients R x.1 x.2.1 x.2.2
  left_inv := reconstruct R
  right_inv x := by simp

@[simp] theorem coeff_zero (n : Fin 3) : coeff R n (0 : Ring R)=0 := map_zero _
@[simp] theorem coeff_add (n : Fin 3) (x y : Ring R) :
    coeff R n (x+y)=coeff R n x+coeff R n y := map_add _ _ _

/-- Literal coefficient convolution in the ACTUAL quotient. -/
theorem coeff_zero_mul (x y : Ring R) :
    coeff R 0 (x*y)=coeff R 0 x*coeff R 0 y := by
  induction x using Quotient.inductionOn' with | _ f =>
    induction y using Quotient.inductionOn' with | _ g =>
      exact Polynomial.mul_coeff_zero f g

theorem coeff_one_mul (x y : Ring R) :
    coeff R 1 (x*y)=coeff R 0 x*coeff R 1 y+coeff R 1 x*coeff R 0 y := by
  induction x using Quotient.inductionOn' with | _ f =>
    induction y using Quotient.inductionOn' with | _ g =>
      exact Polynomial.mul_coeff_one f g

theorem coeff_two_mul (x y : Ring R) :
    coeff R 2 (x*y)=coeff R 0 x*coeff R 2 y+
      coeff R 1 x*coeff R 1 y+coeff R 2 x*coeff R 0 y := by
  induction x using Quotient.inductionOn' with | _ f =>
    induction y using Quotient.inductionOn' with | _ g =>
      change (f*g).coeff 2=f.coeff 0*g.coeff 2+f.coeff 1*g.coeff 1+f.coeff 2*g.coeff 0
      rw [Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map]
      simp [Finset.sum_range_succ]
      rfl

/-- Constant coefficient is a genuine ring homomorphism from the real quotient. -/
def constantCoeff : Ring R →+* R where
  toFun := coeff R 0
  map_zero' := map_zero _
  map_one' := by change (1 : Polynomial R).coeff 0=1; simp
  map_add' := map_add _
  map_mul' := coeff_zero_mul R

@[simp] theorem constantCoeff_apply (x : Ring R) : constantCoeff R x=coeff R 0 x := rfl

/-- Vanishing in the actual quotient means actual polynomial divisibility by t^3. -/
theorem mk_eq_zero_iff_dvd (f : Polynomial R) :
    mk R f=0 ↔ (Polynomial.X : Polynomial R)^3∣f := by
  rw [mk,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton

#print axioms coeff
#print axioms mk_eq_iff_coeff
#print axioms reconstruct
#print axioms coefficientEquiv
#print axioms coeff_two_mul
#print axioms constantCoeff
end TruncatedPolynomialCube433
