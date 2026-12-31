module

public import IntegralOfSpectralNorm433
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.Topology.Algebra.Valued.NormedValued

@[expose] public section


noncomputable section

open scoped NNReal

namespace LiftingCharZero.PadicFixedDeterminant

variable {R K E : Type*} [CommRing R] [NontriviallyNormedField K]
variable [IsUltrametricDist K] [CompleteSpace K]
variable [NormedField E] [IsUltrametricDist E]
variable [Algebra R K] [Algebra R E] [Algebra K E] [IsScalarTower R K E]
variable [Algebra.IsAlgebraic K E]

/-- If the base ring is identified with the actual base norm's unit ball,
the extension's spectral unit ball is the actual integral closure. -/
def spectral_unitBall_integralClosure_equiv433
    (e₀ : R ≃+* ultrametricIntegralRing433 K)
    (he₀ : ∀ r, algebraMap R K r = (e₀ r : K))
    (hE : ∀ x : E, ‖x‖ = spectralNorm K E x) :
    ↥(integralClosure R E) ≃+* ultrametricIntegralRing433 E := by
  let A := ultrametricIntegralRing433 K
  let O := ultrametricIntegralRing433 E
  letI : Algebra A E := ((algebraMap K E).comp A.subtype).toAlgebra
  have hInt (x : E) (hx : ‖x‖ ≤ 1) : IsIntegral R x := by
    have hnorm : spectralNorm K E x ≤ 1 := (hE x) ▸ hx
    obtain ⟨f, hm, hf⟩ := isIntegral_over_unitBall_of_spectralNorm_le_one433 K E x hnorm
    have hcomp : (algebraMap R E).comp e₀.symm.toRingHom = algebraMap A E := by
      apply RingHom.ext
      intro y
      change algebraMap R E (e₀.symm y) = algebraMap K E (y : K)
      rw [IsScalarTower.algebraMap_apply R K E, he₀, e₀.apply_symm_apply]
    refine ⟨f.map e₀.symm.toRingHom, hm.map _, ?_⟩
    change Polynomial.eval₂ (algebraMap R E) x (f.map e₀.symm.toRingHom) = 0
    rw [Polynomial.eval₂_map, hcomp]
    exact hf
  have hR (r : R) : ‖algebraMap R E r‖ ≤ 1 := by
    rw [hE, IsScalarTower.algebraMap_apply R K E, spectralNorm_extends, he₀]
    exact norm_integral_element433 K (e₀ r)
  let inc := (algebraMap R E).codRestrict O hR
  letI : Algebra R O := inc.toAlgebra
  let : IsScalarTower R O E := IsScalarTower.of_algebraMap_eq' rfl
  let v : Valuation E ℝ≥0 := NormedField.valuation
  have hv : v.Integers O := by
    refine ⟨Subtype.coe_injective, ?_, ?_⟩
    · intro y
      change ‖(y : E)‖₊ ≤ 1
      exact_mod_cast y.2
    · intro y hy
      change ‖y‖₊ ≤ 1 at hy
      have hy' : ‖y‖ ≤ 1 := by exact_mod_cast hy
      exact ⟨⟨y, hy'⟩, rfl⟩
  have hNorm (x : E) (hx : IsIntegral R x) : ‖x‖ ≤ 1 := by
    have hx' : IsIntegral O x := hx.tower_top
    have hb := hv.isIntegral_iff_v_le_one.mp hx'
    change ‖x‖₊ ≤ 1 at hb
    exact_mod_cast hb
  exact {
    toFun := fun x => ⟨x, hNorm x x.2⟩
    invFun := fun x => ⟨x, hInt x x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
  }

@[simp] theorem spectral_unitBall_integralClosure_equiv433_apply_coe
    (e₀ : R ≃+* ultrametricIntegralRing433 K)
    (he₀ : ∀ r, algebraMap R K r = (e₀ r : K))
    (hE : ∀ x : E, ‖x‖ = spectralNorm K E x) (x : integralClosure R E) :
    (spectral_unitBall_integralClosure_equiv433 e₀ he₀ hE x : E) = (x : E) := rfl

#print axioms spectral_unitBall_integralClosure_equiv433
#print axioms spectral_unitBall_integralClosure_equiv433_apply_coe

end LiftingCharZero.PadicFixedDeterminant
