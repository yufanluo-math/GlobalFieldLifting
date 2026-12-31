module

public import NewProof.SelmerKind
public import GroundTheory.GlobalFields.SemilocalAlgebras.Finite
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Places above p and the global degree identity

The comparison of prime predicates adapts the proof in
MainNumberOverP433 to an arbitrary number field. The sum is the
usual ramification-index times residue-degree formula.
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField IsDedekindDomain NewProof.Local GroundTheory.Global
open scoped GroundTheory.Global.SemiLocal
set_option maxRecDepth 6500
set_option maxHeartbeats 450000
variable {K : Type} [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]

def primeBelow : FinPlace ℚ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p,Fact.out⟩

theorem over_iff (v : FinPlace K) : v.asIdeal.LiesOver (primeBelow p).asIdeal ↔ Above p v := by
  let q := v.under (𝓞 ℚ)
  have memUnder : (p : 𝓞 ℚ) ∈ q.asIdeal ↔ Above p v := by
    change algebraMap (𝓞 ℚ) (𝓞 K) (p : 𝓞 ℚ) ∈ v.asIdeal ↔ _
    rw [map_natCast]
    rfl
  have dvd : (Rat.HeightOneSpectrum.primesEquiv q).val ∣ p ↔ Above p v := by
    change Rat.HeightOneSpectrum.natGenerator q ∣ p ↔ _
    rw [Rat.HeightOneSpectrum.natGenerator_dvd_iff,
      ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) p,
      Ideal.apply_mem_of_equiv_iff, memUnder]
  rw [← dvd,(Fact.out : p.Prime).dvd_iff_eq (Rat.HeightOneSpectrum.primesEquiv q).property.ne_one]
  constructor
  · intro h
    have eq : primeBelow p = q := HeightOneSpectrum.asIdeal_injective h.over
    rw [← eq]
    exact (congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
      (⟨p,Fact.out⟩ : Nat.Primes))).symm
  · intro h
    have eq : primeBelow p = q := by
      apply (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
      exact ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
        (⟨p,Fact.out⟩ : Nat.Primes)).trans (Subtype.ext h)
    exact ⟨congrArg HeightOneSpectrum.asIdeal eq⟩

theorem sum_degree (K : Type) [Field K] [NumberField K] :
    (∑ v : SemiLocal.PlacesOver K (primeBelow p), localDegree v.val) = Module.finrank ℚ K :=
  SemiLocal.sum_ramificationIdx_mul_inertiaDeg K (primeBelow p)

theorem localDegree_eq (v : FinPlace K) [v.asIdeal.LiesOver (primeBelow p).asIdeal] :
    localDegree v = Module.finrank ((primeBelow p).adicCompletion ℚ) (v.adicCompletion K) :=
  (SemiLocal.finrank_eq_ramificationIdx_mul_inertiaDeg K (primeBelow p) v).symm

#print axioms over_iff
#print axioms sum_degree
#print axioms localDegree_eq
end NewProof.Selmer.Number
