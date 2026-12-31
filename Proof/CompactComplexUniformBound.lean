module

public import Mathlib

@[expose] public section


/-! Clearing the denominators of a split exact matrix complex, once for
all its finite coefficient reductions. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R E I J K : Type*} [CommRing R] [IsDomain R] [Field E]
  [Algebra R E] [IsFractionRing R E]
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]

theorem integral_matrix_contraction_up_to_scalar (A : Matrix J I R) (B : Matrix K J R)
    (s : Matrix I J E) (t : Matrix J K E)
    (h : A.map (algebraMap R E) * s + t * B.map (algebraMap R E) = 1) :
    ∃ (a : R) (s₀ : Matrix I J R) (t₀ : Matrix J K R), a ≠ 0 ∧ A * s₀ + t₀ * B = a • 1 := by
  let f : (I × J) ⊕ (J × K) → E := Sum.elim (fun x => s x.1 x.2) (fun x => t x.1 x.2)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) f
  have hden (i : (I × J) ⊕ (J × K)) : ∃ z : R, algebraMap R E z = (d : R) • f i := hd i
  choose z hz using hden
  let s₀ : Matrix I J R := of (fun i j => z (.inl (i, j)))
  let t₀ : Matrix J K R := of (fun j k => z (.inr (j, k)))
  refine ⟨d, s₀, t₀, mem_nonZeroDivisors_iff_ne_zero.mp d.prop, ?_⟩
  have hs : s₀.map (algebraMap R E) = (d : R) • s := by
    ext i j
    exact hz (.inl (i, j))
  have ht : t₀.map (algebraMap R E) = (d : R) • t := by
    ext j k
    exact hz (.inr (j, k))
  have hinj : Function.Injective ((algebraMap R E).mapMatrix : Matrix J J R →+* Matrix J J E) := by
    intro X Y hXY
    ext i j
    exact (IsFractionRing.injective R E) (congrArg (fun Z : Matrix J J E => Z i j) hXY)
  apply hinj
  rw [map_add]
  change (A * s₀).map (algebraMap R E) + (t₀ * B).map (algebraMap R E) = _
  rw [Matrix.map_mul, Matrix.map_mul, hs, ht, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, h]
  ext i j
  change (d : R) • ((1 : Matrix J J E) i j) =
    algebraMap R E ((d : R) * ((1 : Matrix J J R) i j))
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij, Algebra.smul_def]

omit [IsDomain R] in
theorem matrix_contraction_annihilator_baseChange {S : Type*} [CommRing S] (φ : R →+* S)
    (A : Matrix J I R) (B : Matrix K J R) (s₀ : Matrix I J R) (t₀ : Matrix J K R)
    (a : R) (hc : A * s₀ + t₀ * B = a • 1)
    (x : J → S) (hx : B.map φ *ᵥ x = 0) :
    ∃ y : I → S, A.map φ *ᵥ y = φ a • x := by
  have h := congrArg φ.mapMatrix hc
  rw [map_add] at h
  change (A * s₀).map φ + (t₀ * B).map φ = _ at h
  rw [Matrix.map_mul, Matrix.map_mul] at h
  have he : (φ.mapMatrix (a • (1 : Matrix J J R))) = φ a • (1 : Matrix J J S) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [he] at h
  refine ⟨s₀.map φ *ᵥ x, ?_⟩
  have hv := congrArg (fun T : Matrix J J S => T *ᵥ x) h
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hx, mulVec_zero, add_zero,
    smul_mulVec, one_mulVec] at hv
  exact hv

#print axioms integral_matrix_contraction_up_to_scalar
#print axioms matrix_contraction_annihilator_baseChange

end LiftingAudit
