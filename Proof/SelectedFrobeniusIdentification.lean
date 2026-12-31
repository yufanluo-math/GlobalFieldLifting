module

public import ActualFramedChebotarev
public import AdicPrimeNorm
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.RamificationInertia.Ramification

@[expose] public section


noncomputable section

namespace LiftingAudit.SelectedFrobeniusIdentification

open Algebra Ideal IsDedekindDomain ActualFramedChebotarev AdicPrimeNorm

variable (A B K L : Type*) [CommRing A] [IsDedekindDomain A] [CommRing B]
  [IsDedekindDomain B] [Field K] [Field L] [Algebra A B] [Algebra A K] [IsFractionRing A K]
  [Algebra B L] [Algebra K L] [Algebra A L] [IsScalarTower A B L] [IsScalarTower A K L]
  [IsIntegralClosure B A L] [FiniteDimensional K L] [Module.Finite A B]
  [Module.IsTorsionFree A B] [Algebra.IsIntegral A B]

variable (v : HeightOneSpectrum A) (P : Ideal.primesOver v.asIdeal B)
  [Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers K))]

local notation "q" => Fintype.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K))

/-- A localized automorphism with arithmetic Frobenius residue action
    at the same upper prime gives the same exact framed automorphism
    in the global finite Galois cutout. The kernel of the reduction map
    states the compatibility with the chosen prolongation. -/
theorem eq_selected_of_local_residue {κ : Type*} [CommRing κ] (reduce : B →+* κ)
    (center : RingHom.ker reduce = P.1)
    {σ φ : L ≃ₐ[K] L} (selected : AtPrime A B K L v P σ)
    (local_arithmetic : ∀ x : B,
      reduce (galRestrict A K L B φ x) = reduce x ^ q) :
    φ = σ := by
  have hcard := residue_card_eq (K := K) v
  have hp : v.asIdeal ≠ ⊥ := v.ne_bot
  have hP : P.1.under A = v.asIdeal := (P.1.over_def v.asIdeal).symm
  let : Finite (A ⧸ v.asIdeal) :=
    Finite.of_equiv _ (residueEquiv (K := K) v).symm.toEquiv
  let : Finite (A ⧸ P.1.under A) :=
    Finite.of_equiv _ (Ideal.quotEquivOfEq hP.symm).toEquiv
  let : PerfectField (P.1.under A).ResidueField := inferInstance
  have hunr : P.1.ramificationIdx A = 1 := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.1 hp]
    exact selected.1
  let : Algebra.IsUnramifiedAt A P.1 := Ideal.ramificationIdx_eq_one_iff.mp hunr
  have hl : (galRestrict A K L B φ).toAlgHom.IsArithFrobAt P.1 := by
    intro x
    rw [hP, hcard, ← center, RingHom.mem_ker, map_sub, map_pow, sub_eq_zero]
    exact local_arithmetic x
  have hs : (galRestrict A K L B σ).toAlgHom.IsArithFrobAt P.1 := by
    intro x
    rw [hP, ← Ideal.Quotient.eq, map_pow]
    exact selected.2 x
  have h := hl.eq_of_isUnramifiedAt hs P.1.primeCompl_le_nonZeroDivisors
  apply (galRestrict A K L B).injective
  apply AlgEquiv.ext
  intro x
  exact DFunLike.congr_fun h x

#print axioms eq_selected_of_local_residue

end LiftingAudit.SelectedFrobeniusIdentification
