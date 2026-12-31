module

public import NewProof.FramedBaseChange
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Changing the equations in a special fibre

The regular sequence supplied after enlarging coefficients need not
consist of the reductions of the chosen integral generators. A minor
surviving for one generating family survives for any other generating
family of the same length, in the same columns. This proof only uses
the product rule and the determinant of a square matrix product.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries Matrix

variable {σ R S : Type*} [CommRing R] [CommRing S] {r : ℕ}

def partials (a : Fin r → σ) (F : Fin r → MvPowerSeries σ R) :
    Matrix (Fin r) (Fin r) (MvPowerSeries σ R) :=
  Matrix.of fun i j => pderiv (R := R) (a j) (F i)

theorem partials_change (q : MvPowerSeries σ R →+* S)
    (a : Fin r → σ) (F G : Fin r → MvPowerSeries σ R)
    (hF : ∀ i, q (F i) = 0) (hG : ∀ i, G i ∈ Ideal.span (Set.range F)) :
    ∃ C : Matrix (Fin r) (Fin r) S,
      q.mapMatrix (partials a G) = C * q.mapMatrix (partials a F) := by
  choose c hc using fun i => Ideal.mem_span_range_iff_exists_fun.mp (hG i)
  refine ⟨Matrix.of (fun i j => q (c i j)),?_⟩
  apply Matrix.ext
  intro i j
  change q (pderiv (R := R) (a j) (G i)) = _
  rw [← hc i,map_sum,map_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hF,zero_mul,add_zero]
  rfl

theorem minor_change (P : Ideal (MvPowerSeries σ R)) (a : Fin r → σ)
    (F G : Fin r → MvPowerSeries σ R) (hf : P = Ideal.span (Set.range F))
    (hg : P = Ideal.span (Set.range G)) (h : (partials a G).det ∉ P) :
    (partials a F).det ∉ P := by
  let q := Ideal.Quotient.mk P
  have hF (i : Fin r) : q (F i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (hf.symm ▸ Ideal.subset_span (Set.mem_range_self i))
  have hG (i : Fin r) : G i ∈ Ideal.span (Set.range F) := by
    rw [← hf,hg]; exact Ideal.subset_span (Set.mem_range_self i)
  obtain ⟨C,hC⟩ := partials_change q a F G hF hG
  intro he
  apply h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (partials a G).det = 0
  rw [RingHom.map_det,hC,Matrix.det_mul,← RingHom.map_det,
    show q (partials a F).det = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr he,mul_zero]

theorem minor_map (f : R →+* S) (a : Fin r → σ) (F : Fin r → MvPowerSeries σ R) :
    MvPowerSeries.map f (partials a F).det =
      (partials a (fun j => MvPowerSeries.map f (F j))).det := by
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change MvPowerSeries.map f (pderiv (R := R) (a j) (F i)) = pderiv (R := S) (a j) _
  ext d
  simp only [coeff_map,coeff_pderiv,map_mul,map_add,map_natCast,map_one]

theorem residue_map_ideal {A B : Type*} [CommRing A] [CommRing B]
    (f : R →+* S) (red : R →+* A) (red' : S →+* B) (i : A →+* B)
    (h : red'.comp f = i.comp red) (J : Ideal (MvPowerSeries σ R)) :
    (J.map (MvPowerSeries.map f)).map (MvPowerSeries.map red') =
      (J.map (MvPowerSeries.map red)).map (MvPowerSeries.map i) := by
  rw [Ideal.map_map,Ideal.map_map,← MvPowerSeries.map_comp,← MvPowerSeries.map_comp,h]

theorem image_family (f : R →+* S) (F : Fin r → R) :
    (Ideal.span (Set.range F)).map f = Ideal.span (Set.range fun j => f (F j)) := by
  rw [Ideal.map_span,← Set.range_comp]; rfl

#print axioms minor_change
end NewProof.Framed
