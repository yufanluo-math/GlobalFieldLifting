module

public import ActualFramedChebotarev
public import AdicPrimeNorm

@[expose] public section


noncomputable section

namespace LiftingAudit.SelectedAdicCenter

open Algebra Ideal IsDedekindDomain AdicPrimeNorm

variable (A B K L : Type*) [CommRing A] [IsDedekindDomain A] [CommRing B]
  [Field K] [Field L] [Algebra A B] [Algebra A K] [IsFractionRing A K]
  [Algebra B L] [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
  [IsIntegralClosure B A L] [FiniteDimensional K L] [IsGalois K L]
variable (v : HeightOneSpectrum A)

local notation "κᵥ" => IsLocalRing.ResidueField (v.adicCompletionIntegers K)

/-- Any residue map on the cutout compatible with the actual base
    completion reduction can be reframed, by a Galois automorphism,
    to have precisely the upper prime selected by simultaneous
    avoidance as its kernel. -/
theorem exists_reframed_reduction {κ : Type*} [Field κ]
    (reduce : B →+* κ) (baseInclusion : κᵥ →+* κ)
    (baseCommutes : reduce.comp (algebraMap A B) =
      baseInclusion.comp (reduction (K := K) v))
    (selected : Ideal.primesOver v.asIdeal B) :
    ∃ g : L ≃ₐ[K] L,
      RingHom.ker (reduce.comp (galRestrict A K L B g).toRingHom) = selected.1 := by
  have hprime : (RingHom.ker reduce).IsPrime := RingHom.ker_isPrime reduce
  have hcenter : (RingHom.ker reduce).under A = v.asIdeal := by
    change RingHom.ker (reduce.comp (algebraMap A B)) = _
    rw [baseCommutes, RingHom.ker_comp_of_injective _ baseInclusion.injective,
      reduction_kernel]
  have hOver : (RingHom.ker reduce).LiesOver v.asIdeal := ⟨hcenter.symm⟩
  obtain ⟨g, hg⟩ := Ideal.exists_comap_galRestrict_eq A K L B
    (show RingHom.ker reduce ∈ Ideal.primesOver v.asIdeal B from ⟨hprime, hOver⟩)
    selected.property
  exact ⟨g, hg⟩

omit [IsGalois K L] in
/-- An actual selected-prime arithmetic Frobenius provides the
    finiteness of the local residue field required by the window. -/
theorem finite_residue_of_atPrime (selected : Ideal.primesOver v.asIdeal B)
    {g : L ≃ₐ[K] L} (h : ActualFramedChebotarev.AtPrime A B K L v selected g) :
    Finite κᵥ := by
  have hfin : Finite (A ⧸ v.asIdeal) := by
    by_contra hnf
    let : Infinite (A ⧸ v.asIdeal) := not_finite_iff_infinite.mp hnf
    have hzero := h.2 (0 : B)
    rw [map_zero, Nat.card_eq_zero_of_infinite, pow_zero] at hzero
    exact zero_ne_one hzero
  exact Finite.of_equiv _ (residueEquiv (K := K) v).toEquiv

#print axioms finite_residue_of_atPrime
#print axioms exists_reframed_reduction

end LiftingAudit.SelectedAdicCenter
