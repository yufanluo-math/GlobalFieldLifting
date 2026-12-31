module

public import SelectedFrobeniusIdentification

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

/-- Trivial action on residue at the same chosen upper prime forces
    the local inertia element's restriction to the selected cutout
    to be trivial. -/
theorem eq_one_of_local_inertia {κ : Type*} [CommRing κ] (reduce : B →+* κ)
    (center : RingHom.ker reduce = P.1)
    {σ τ : L ≃ₐ[K] L} (selected : AtPrime A B K L v P σ)
    (local_inertia : ∀ x : B, reduce (galRestrict A K L B τ x) = reduce x) :
    τ = 1 := by
  have hσ (x : B) : reduce (galRestrict A K L B σ x) = reduce x ^ q := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, center,
      ← Ideal.Quotient.eq, map_pow, ← residue_card_eq (K := K) v]
    exact selected.2 x
  have hτσ (x : B) : reduce (galRestrict A K L B (τ * σ) x) = reduce x ^ q := by
    rw [map_mul, AlgEquiv.mul_apply, local_inertia, hσ]
  have hh := eq_selected_of_local_residue A B K L v P reduce center selected hτσ
  exact mul_right_cancel (hh.trans (one_mul σ).symm)

#print axioms eq_one_of_local_inertia

end LiftingAudit.SelectedFrobeniusIdentification
