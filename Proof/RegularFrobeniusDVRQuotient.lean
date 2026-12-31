module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

@[expose] public section


noncomputable section

open scoped Padic

namespace RegularFrobenius

variable {R : Type*} [CommRing R]

/-- Actual scalar coefficients at the specified uniformizer depth. -/
abbrev DVRMod (π : R) (n : ℕ) := R ⧸ Ideal.span {π ^ n}

abbrev dvrReduce (π : R) (n : ℕ) : R →+* DVRMod π n := Ideal.Quotient.mk _

def dvrReduceResidue [IsLocalRing R] (π : R) (hπ : Irreducible π) (n : ℕ) (hn : 0 < n) :
    DVRMod π n →+* IsLocalRing.ResidueField R :=
  Ideal.Quotient.lift _ (IsLocalRing.residue R) (by
    change Ideal.span {π ^ n} ≤ RingHom.ker (IsLocalRing.residue R)
    apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    change IsLocalRing.residue R (π ^ n) = 0
    have hπ' : IsLocalRing.residue R π = 0 := by
      by_contra hne
      exact hπ.not_isUnit ((IsLocalRing.residue_ne_zero_iff_isUnit π).mp hne)
    rw [map_pow, hπ', zero_pow (ne_of_gt hn)])

theorem reduction_eq_iff_dvd (π : R) (n : ℕ) {a b : R} :
    dvrReduce π n a = dvrReduce π n b ↔ π ^ n ∣ a - b :=
  Ideal.Quotient.eq.trans Ideal.mem_span_singleton

def dvrReduceBetween (π : R) {m n : ℕ} (h : m ≤ n) :
    DVRMod π n →+* DVRMod π m :=
  Ideal.Quotient.lift _ (dvrReduce π m) fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr
      ((Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow π h)) hx)

theorem dvrReduceBetween_comp (π : R) {m n : ℕ} (h : m ≤ n) :
    (dvrReduceBetween π h).comp (dvrReduce π n) = dvrReduce π m :=
  Ideal.Quotient.lift_comp_mk _ _ _

/-- The finite retained cyclotomic coordinate with the manuscript's
coefficient embedding and depth. -/
def retainedNorm {p : ℕ} [Fact p.Prime] (f : ℤ_[p] →+* R) (π : R) (n : ℕ) :
    ℤ_[p]ˣ →* (DVRMod π n)ˣ :=
  Units.map ((dvrReduce π n).comp f).toMonoidHom

theorem norm_difference_divisible_of_retained_coordinate {p : ℕ} [Fact p.Prime]
    (f : ℤ_[p] →+* R) (π : R) (n : ℕ) {N Q₀ : ℤ_[p]ˣ}
    (h : retainedNorm f π n N = retainedNorm f π n Q₀) :
    π ^ n ∣ f (N : ℤ_[p]) - f (Q₀ : ℤ_[p]) :=
  (reduction_eq_iff_dvd π n).mp (congrArg Units.val h)

/-- Matrix and square-root precisions, including the requirement to
stay beyond the prescribed depth of all eigenvalue gaps. -/
def normPrecision (m e s : ℕ) : ℕ := max (m + e) (max (s + 1) (3 * e))

#print axioms dvrReduceBetween_comp
#print axioms norm_difference_divisible_of_retained_coordinate

end RegularFrobenius
