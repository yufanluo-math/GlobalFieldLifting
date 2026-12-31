module

public import NewProof.DiagonalRational
public import NewProof.DiagonalEqualChar
public import NewProof.DiagonalMixedChar
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Rational diagonal rigidity, both characteristics

The equal-characteristic statement applies to every subgroup containing
the principal special linear group and the indicated diagonal matrices.
The mixed-characteristic statement needs only containment of the
principal special linear group. Quotient-valued cocycles are expressed
by continuous matrix representatives, with all identities modulo scalars.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix IsLocalRing

variable {n R F : Type*} [DecidableEq n] [Fintype n] [CommRing R] [Field F]
  {r : R →+* F} {t : R} {H : Subgroup (GL n R)}

def HasDiagonals (H : Subgroup (GL n R)) (t : R) : Prop :=
  ∀ i : n, ∃ a : H, a.val.val = 1 + single i i t

def Tests {S : Type*} (t : R) (f : H → Matrix n n S) : Prop :=
  ∀ (i : n) (a : H), a.val.val = 1 + single i i t → ∀ k l, f a k k = f a l l

theorem marked_of_tests {f : H → Matrix n n F} (hm : HasDiagonals H t) (ht : Tests t f) :
    RootLattice.Marked (σ := inclusion H r) (r := r) (t := t) f := by
  intro i j hij
  obtain ⟨a, ha⟩ := hm i
  let v (k : n) := if k = i then r (1 + t) else 1
  refine ⟨a, v, ?_, by simp [v, hij.symm], ht i a ha i j⟩
  change a.val.val.map r = _
  rw [ha, Matrix.map_add _ (map_add r), Matrix.map_one _ (map_zero r) (map_one r),
    Matrix.map_single]
  ext k l
  by_cases hkl : k = l
  · subst l
    by_cases hki : k = i
    · subst k; simp [v]
    · simp [v, hki, Ne.symm hki]
  · rw [Matrix.add_apply, Matrix.one_apply_ne hkl, diagonal_apply_ne _ hkl,
      Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hkl (h.1.symm.trans h.2)), add_zero]

variable [Nonempty n] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]

theorem rational_mixed (p : ℕ) [Fact p.Prime] [CharZero F]
    [IsLocalRing R] [Infinite R] [TopologicalSpace R] [IsTopologicalRing R]
    [Algebra ℤ_[p] R] [Algebra.IsAlgebraic ℤ_[p] R]
    (hinj : Function.Injective (algebraMap ℤ_[p] R)) (hp : Continuous (algebraMap ℤ_[p] R))
    (hr : Function.Injective r) (hcont : Continuous r) (ht : t ∈ maximalIdeal R) (ht0 : r t ≠ 0)
    (hH : principalSL t ≤ H) {f : H → Matrix n n F} (hcf : Continuous f)
    (hf : Crossed (inclusion H r) f) :
    ∃ A : Matrix n n F, ∀ g : H, Congr (f g) (boundary (inclusion H r) A g) := by
  let M := lattice hr ht ht0 hH
  have hreg := regular_of_continuous hr ht ht0 hH hcf
  apply rational_of_slopes hr ht ht0 hH hf
  intro B hB
  apply M.slopes_of_linear (hf.adjust_of B) hB
  intro i j hij x
  exact padic_linearity p hinj hp hr hcont ht0 (M.regular_adjust hcont hreg B i j hij)
    (M.coeff_square (hf.adjust_of B) hB hij) x

open PowerSeries
open scoped PowerSeries.WithPiTopology

variable {k : Type*} [Field k]

theorem series_infinite : Infinite (k⟦X⟧) := by
  apply Infinite.of_injective (fun m : ℕ => (X : k⟦X⟧)^m)
  intro m z he
  have hc := congrArg (coeff m) he
  rw [coeff_X_pow_self, coeff_X_pow] at hc
  by_contra h
  rw [if_neg h] at hc
  exact one_ne_zero hc

theorem series_maximal : (X : k⟦X⟧) ∈ maximalIdeal (k⟦X⟧) := by
  rw [maximalIdeal_eq_span_X]
  exact Ideal.subset_span rfl

variable [Finite k] [TopologicalSpace k] [DiscreteTopology k]
    {φ : k⟦X⟧ →+* F} {K : Subgroup (GL n (k⟦X⟧))}

theorem rational_equal (hφ : Function.Injective φ) (hcont : Continuous φ)
    (hK : principalSL X ≤ K) (hm : HasDiagonals K X) {f : K → Matrix n n F}
    (hcf : Continuous f) (hf : Crossed (inclusion K φ) f) (htest : Tests X f) :
    ∃ A : Matrix n n F, ∀ g : K, Congr (f g) (boundary (inclusion K φ) A g) := by
  let : Infinite (k⟦X⟧) := series_infinite
  have hx : φ X ≠ 0 := (map_ne_zero_iff φ hφ).mpr X_ne_zero
  let M := lattice hφ series_maximal hx hK
  have hreg := regular_of_continuous hφ series_maximal hx hK hcf
  apply rational_of_slopes hφ series_maximal hx hK hf
  intro B hB
  have hmark := RootLattice.marked_adjust (marked_of_tests (r := φ) hm htest) B
  apply M.slopes_of_linear (hf.adjust_of B) hB
  intro i j hij x
  exact powerSeries_linearity hφ hcont (M.regular_adjust hcont hreg B i j hij)
    (M.coeff_square (hf.adjust_of B) hB hij)
    (M.coeff_marked (hf.adjust_of B) hB hij hmark) x

#print axioms rational_equal
#print axioms rational_mixed
end NewProof.Diagonal
