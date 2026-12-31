module

public import NewProof.TruncEval

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Homogeneous coordinates, including the effect of killing some blocks
and retaining the others. Projection of a monomial either vanishes or
keeps its total degree, even when different variables become equal. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded MvPolynomial Finset

variable {k D I R : Type} [CommRing k] [CommRing R] {h j n p : ℕ}


def power (k : Type) [CommRing k] (h : ℕ) (l : D →₀ ℕ) : Alg D k h :=
  project h (monomial l 1)

theorem power_prod (l : D →₀ ℕ) : power k h l = l.prod (fun i n => var (k := k) h i ^ n) := by
  unfold power
  rw [← prod_X_pow_eq_monomial,map_prod]
  simp only [Finsupp.prod,var,map_pow]

theorem power_single (i : D) : power k h (Finsupp.single i 1) = var h i := rfl

theorem power_mem (k : Type) [CommRing k] (h : ℕ) (l : D →₀ ℕ) :
    power k h l ∈ aug D k h ^ Finsupp.degree l := by
  nontriviality k
  rw [aug,layerIdeal,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _
    ((monomial_mem_pow_idealOfVars_iff _ l (one_ne_zero (α := k))).mpr le_rfl)

@[simp] theorem reduce_power (hj : j ≤ h) (l : D →₀ ℕ) :
    reduce hj (power k h l) = power k j l := rfl

theorem span_power (D k : Type) [CommRing k] (h j : ℕ) :
    aug D k h ^ j = Ideal.span {x | ∃ l : D →₀ ℕ, Finsupp.degree l = j ∧ power k h l = x} := by
  rw [aug,layerIdeal,← Ideal.map_pow,pow_idealOfVars_eq_span j,Ideal.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y,⟨l,hl,rfl⟩,rfl⟩
    exact ⟨l,hl,rfl⟩
  · rintro ⟨l,hl,rfl⟩
    exact ⟨_,⟨l,hl,rfl⟩,rfl⟩

variable [DecidableEq I]

theorem spec_power (s : Finset I) (l : D × I →₀ ℕ) :
    specialize h s (power k h l) = 0 ∨
      specialize h s (power k h l) = power k h (l.mapDomain Prod.fst) := by
  have e : specialize h s (power k h l) = l.prod (fun i n => assign k h s i ^ n) := by
    rw [power,spec_monomial,map_one,one_mul]
  rw [e]
  by_cases hs : ∀ i ∈ l.support, i.2 ∈ s
  · right
    rw [power_prod,Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
      (fun _ a b => pow_add _ a b)]
    exact Finsupp.prod_congr fun i hi => by simp [assign,hs i hi]
  · left
    push Not at hs
    obtain ⟨i,hi,he⟩ := hs
    exact prod_eq_zero hi (by simp [assign,he,zero_pow (Finsupp.mem_support_iff.mp hi)])

theorem retain_variable {s : Finset I} {i : I} (hi : i ∈ s) (d : D) :
    specialize (k := k) h s (var h (d,i)) = var h d := by
  simp [assign,hi]

#print axioms span_power
#print axioms spec_power
end NewProof.Trunc
end
