module

public import NewProof.SelmerDegree
public import NewProof.SelmerPadicMap

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The rank at a place above p for the original scalar map

The completion comparison works with any p-adic scalar structure
on the local field used by a deformation model.
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField IsDedekindDomain NewProof.Local GroundTheory.Global
open scoped GroundTheory.Global.SemiLocal Padic WithZero
set_option maxRecDepth 6500
set_option maxHeartbeats 450000
variable {K : Type} [Field K] [NumberField K]

theorem localDegree_padic (p : ℕ) [Fact p.Prime] (v : FinPlace K) (hv : Above p v)
    [Algebra ℚ_[p] (v.adicCompletion K)] :
    localDegree v = Module.finrank ℚ_[p] (v.adicCompletion K) := by
  have : v.asIdeal.LiesOver (primeBelow p).asIdeal := (over_iff p v).mpr hv
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  refine (localDegree_eq p v).trans ?_
  let V : Valuation (v.adicCompletion K) ℤᵐ⁰ := Valued.v
  have hp : V (p : v.adicCompletion K) < 1 := by
    have val := (v.valuation_lt_one_iff_mem (K := K) (p : 𝓞 K)).mpr hv
    rw [← v.valuedAdicCompletion_eq_valuation] at val
    simpa only [map_natCast] using val
  let : Algebra ℚ ((primeBelow p).adicCompletion ℚ) :=
    HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ _
  let e : ℚ_[p] ≃+* (primeBelow p).adicCompletion ℚ :=
    (Padic.adicCompletionEquiv (𝓞 ℚ) (⟨p,Fact.out⟩ : Nat.Primes)).toRingEquiv
  symm
  apply Algebra.finrank_eq_of_equiv_equiv e (RingEquiv.refl (v.adicCompletion K))
  exact padicMapUnique V hp _ _

#print axioms localDegree_padic
end NewProof.Selmer.Number
