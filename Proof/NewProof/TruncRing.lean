module
public import Mathlib

public import NewProof.GradedQuotient
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.Algebra.Module.ZMod

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The actual rings A_{d,h} = k[X_i]/(X_i)^h of Proposition 6.2.
The variable set is arbitrary, so D × I can be used before specialization. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded MvPolynomial Finset

variable {k D I R : Type} [CommRing k] [CommRing R] {h j n p : ℕ}


abbrev Alg (D k : Type) [CommRing k] (h : ℕ) := trunc (idealOfVars D k) h
abbrev aug (D k : Type) [CommRing k] (h : ℕ) := layerIdeal (idealOfVars D k) h
abbrev reduce (hj : j ≤ h) : Alg D k h →+* Alg D k j := red _ hj
abbrev project (h : ℕ) : MvPolynomial D k →+* Alg D k h := proj _ h
abbrev scalar (h : ℕ) : k →+* Alg D k h := (project h).comp C
def var (h : ℕ) (i : D) : Alg D k h := project h (X i)

theorem finite_alg [Finite D] [Finite k] : Finite (Alg D k h) := by
  let V := {f : D →₀ ℕ | Finsupp.degree f < h}
  let : Finite V := Finsupp.finite_of_degree_lt h
  choose lift eq using (Ideal.Quotient.mk_surjective (I := idealOfVars D k ^ h))
  let f : Alg D k h → V → k := fun x a => coeff a.val (lift x)
  apply Finite.of_injective f
  intro x y he
  apply Eq.trans (eq x).symm
  apply Eq.trans _ (eq y)
  apply Ideal.Quotient.eq.mpr
  rw [mem_pow_idealOfVars_iff']
  intro a ha
  rw [coeff_sub,sub_eq_zero]
  exact congrFun he ⟨a,ha⟩

theorem var_mem (i : D) : var (k := k) h i ∈ aug D k h :=
  Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self i))

theorem span_variables (D k : Type) [CommRing k] (h : ℕ) :
    aug D k h = Ideal.span (Set.range (var (k := k) h : D → Alg D k h)) := by
  have e := layer_span (R := MvPolynomial D k) (Set.range X) h
  rw [← Set.range_comp] at e
  exact e

theorem aug_zero (D k : Type) [CommRing k] (h : ℕ) : aug D k h ^ h = ⊥ := by
  rw [aug,layerIdeal,← Ideal.map_pow]
  exact Ideal.map_quotient_self _

theorem high_zero {x : Alg D k h} (hx : x ∈ aug D k h ^ j) (le : h ≤ j) : x = 0 := by
  have he := Ideal.pow_le_pow_right le hx
  rwa [aug_zero,Ideal.mem_bot] at he

theorem const_kernel :
    RingHom.ker (constantCoeff : MvPolynomial D k →+* k) = idealOfVars D k := by
  ext x
  rw [RingHom.mem_ker]
  change coeff 0 x = 0 ↔ _
  rw [← pow_one (idealOfVars D k),mem_pow_idealOfVars_iff']
  simp [Finsupp.degree_eq_zero_iff]

def residue (hh : 1 ≤ h) : Alg D k h →+* k :=
  Ideal.Quotient.lift _ constantCoeff (fun x hx => (show x ∈ RingHom.ker constantCoeff by
    rw [const_kernel]
    exact Ideal.pow_le_self (by omega) hx))

@[simp] theorem res_scalar (hh : 1 ≤ h) (x : k) :
    residue (D := D) hh (scalar h x) = x := by
  change constantCoeff (C x : MvPolynomial D k) = x
  simp

@[simp] theorem res_var (hh : 1 ≤ h) (i : D) :
    residue (k := k) hh (var h i) = 0 := by
  change constantCoeff (X i : MvPolynomial D k) = 0
  simp

theorem residue_ker (hh : 1 ≤ h) : RingHom.ker (residue (D := D) (k := k) hh) = aug D k h := by
  ext x
  rw [aug,layerIdeal,Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y,by rw [← const_kernel]; exact hx,rfl⟩
  · rintro ⟨y,h,rfl⟩
    rw [← const_kernel] at h
    exact h

theorem subtract_scalar (hh : 1 ≤ h) (x : Alg D k h) :
    x - scalar h (residue hh x) ∈ aug D k h := by
  rw [← residue_ker hh,RingHom.mem_ker,map_sub,res_scalar,sub_self]

#print axioms finite_alg
#print axioms residue_ker
end NewProof.Trunc
end
