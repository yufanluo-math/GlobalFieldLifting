module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import NewProof.LocalIntegralBall
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Analytic.Inverse

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The tangent of the explicit conjugating curve 1 + t B.
For small t the curve is integral and residually the identity.
This works over the dyadic fields as well. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit Filter Topology IsLocalRing

variable {R E ι β : Type} [CommRing R] [NontriviallyNormedField E]
  [Fintype ι] [DecidableEq ι] {π : R} {j : R →+* E}

theorem map_smul_matrix {S : Type} [CommRing S] (j : R →+* S) (a : R)
    (B : Matrix ι ι R) : j.mapMatrix (a • B) = j a • j.mapMatrix B :=
  Matrix.ext fun _ _ => map_mul j _ _

theorem IntegralBall.small_conjugator [IsLocalRing R] (h : IntegralBall j π)
    (hπ : principalAdicIdeal π = maximalIdeal R) (B : Matrix ι ι R) :
    ∀ᶠ t in 𝓝 (0 : E), ∃ U : GL ι R,
      GeneralLinearGroup.map (residue R) U = 1 ∧ j.mapMatrix U.val = 1 + t • j.mapMatrix B := by
  filter_upwards [Metric.ball_mem_nhds (0 : E) (norm_pos_iff.mpr h.nonzero)] with t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  obtain ⟨a,ha⟩ := (h.integral t).mp (ht.trans h.small).le
  have he : principalAdicMk π 1 a = principalAdicMk π 1 0 :=
    h.congr (by rw [ha, map_zero, sub_zero, pow_one]; exact ht.le)
  have hz : residue R a = 0 := by
    have hu := Ideal.Quotient.eq.mp he
    rw [sub_zero,pow_one,hπ] at hu
    exact (residue_eq_zero_iff _).mpr hu
  let M := 1 + a • B
  have hr : (residue R).mapMatrix M = 1 := by
    rw [show M = _ from rfl,map_add,map_one,map_smul_matrix,hz,zero_smul,add_zero]
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det, ← notMem_maximalIdeal, ← residue_eq_zero_iff, RingHom.map_det,
      hr, Matrix.det_one]
    exact one_ne_zero
  refine ⟨hu.unit, Units.ext ?_, ?_⟩
  · change (residue R).mapMatrix hu.unit.val = 1
    rw [hu.unit_spec, hr]
  · rw [hu.unit_spec, show M = _ from rfl, map_add,map_one,map_smul_matrix,ha]

theorem deriv_entries {α : Type} [Fintype α] {f : E → α → E} {v : α → E} {t : E}
    (h : ∀ i, HasDerivAt (fun s => f s i) (v i) t) : HasDerivAt f v t := by
  have ht := hasFDerivAt_pi.mpr (fun i => (h i).hasFDerivAt)
  have he : (ContinuousLinearMap.pi fun i => ContinuousLinearMap.toSpanSingleton E (v i)) 1 = v := by
    funext i
    exact one_smul E (v i)
  exact he ▸ ht.hasDerivAt

def conjCurve (B M : Matrix ι ι E) (t : E) :=
  (1 + t • B) * M * Ring.inverse (1 + t • B)

theorem conjCurve_zero (B M : Matrix ι ι E) : conjCurve B M 0 = M := by
  simp [conjCurve]

variable [CompleteSpace E]
local instance : NormedRing (Matrix ι ι E) := Matrix.linftyOpNormedRing
local instance : NormedAlgebra E (Matrix ι ι E) := Matrix.linftyOpNormedAlgebra
local instance : CompleteSpace (Matrix ι ι E) := FiniteDimensional.complete E (Matrix ι ι E)

theorem conjCurve_deriv (B M : Matrix ι ι E) : HasDerivAt (conjCurve B M) (B*M-M*B) 0 := by
  let U := fun t : E => 1 + t • B
  have h₀ : U 0 = 1 := by simp [U]
  have hU : HasDerivAt U B 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0 : E)).smul_const B).const_add 1)
  have hi : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight E (Matrix ι ι E) 1 1) (U 0) := by
    rw [h₀]
    simpa only [inv_one,Units.val_one] using! (hasFDerivAt_ringInverse (𝕜 := E) (1 : GL ι E))
  have hi' : HasDerivAt (Ring.inverse ∘ U) (-B) 0 := by
    simpa using! hi.comp_hasDerivAt 0 hU
  have h := (hU.mul_const M).mul hi'
  change HasDerivAt (conjCurve B M) (B*M*Ring.inverse (U 0) + (U 0*M)*(-B)) 0 at h
  simpa [h₀,sub_eq_add_neg] using! h

variable [Fintype β]

def conjugateEntries (j : R →+* E) (A : β → GL ι R) (B : Matrix ι ι R) (t : E) :
    Coords β ι → E := fun i =>
  conjCurve (j.mapMatrix B) (j.mapMatrix (A i.1).val) t i.2.1 i.2.2

omit [CompleteSpace E] [Fintype β] in
theorem conjugateEntries_zero (j : R →+* E) (A : β → GL ι R) (B : Matrix ι ι R) :
    conjugateEntries j A B 0 = entriesOf j (fun i => (A i).val) := by
  funext i
  rw [conjugateEntries, conjCurve_zero]
  rfl

theorem conjugateEntries_deriv (j : R →+* E) (A : β → GL ι R) (B : Matrix ι ι R) :
    HasDerivAt (conjugateEntries j A B)
      (entriesOf j (fun i => B * (A i).val - (A i).val * B)) 0 := by
  apply deriv_entries
  rintro ⟨i,k,l⟩
  let f := (Matrix.entryLinearMap E E k l : Matrix ι ι E →ₗ[E] E).toContinuousLinearMap
  change HasDerivAt (f ∘ conjCurve (j.mapMatrix B) (j.mapMatrix (A i).val))
    (f (j.mapMatrix (B * (A i).val - (A i).val * B))) 0
  rw [map_sub,map_mul,map_mul]
  exact f.hasFDerivAt.comp_hasDerivAt _ (conjCurve_deriv _ _)

omit [CompleteSpace E] [Fintype β] in
theorem conjugateEntries_eq (A : β → GL ι R) {B : Matrix ι ι R} {t : E} {U : GL ι R}
    (hu : j.mapMatrix U.val = 1 + t • j.mapMatrix B) :
    conjugateEntries j A B t = entriesOf j (fun i => (U * A i * U⁻¹).val) := by
  funext i
  have hi : Ring.inverse (j.mapMatrix U.val) = j.mapMatrix (U⁻¹.val) := by
    have h' := Ring.inverse_unit (GeneralLinearGroup.map j U)
    rw [← map_inv] at h'
    exact h'
  change conjCurve _ _ _ _ _ = (j.mapMatrix (U * A i.1 * U⁻¹).val) _ _
  rw [conjCurve, ← hu, hi, Units.val_mul, Units.val_mul, map_mul, map_mul]

end NewProof.Local
