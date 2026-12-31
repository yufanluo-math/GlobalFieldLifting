module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.Tactic

@[expose] public section


noncomputable section

open scoped Topology
open WithZero Multiplicative IsDedekindDomain
open IsLocalRing

namespace LiftingAudit.AdicPrimeNorm

variable {A K : Type*} [CommRing A] [IsDedekindDomain A]
  [Field K] [Algebra A K] [IsFractionRing A K]
variable (v : HeightOneSpectrum A)

local notation "Kᵥ" => v.adicCompletion K
local notation "Oᵥ" => v.adicCompletionIntegers K
local notation "κᵥ" => IsLocalRing.ResidueField Oᵥ

/-- Reduction of the base ring in the ring of integers of the actual
    adic field completion. -/
abbrev reduction : A →+* κᵥ := (residue Oᵥ).comp (algebraMap A Oᵥ)

private theorem mem_maximal_iff (b : Oᵥ) :
    b ∈ maximalIdeal Oᵥ ↔ Valued.v (b : Kᵥ) < 1 :=
  Valuation.mem_maximalIdeal_iff Kᵥ (Valued.v : Valuation Kᵥ ℤᵐ⁰)

theorem reduction_kernel : RingHom.ker (reduction (K := K) v) = v.asIdeal := by
  ext a
  rw [RingHom.mem_ker, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
    mem_maximal_iff (K := K) v]
  change Valued.v ((algebraMap A K a : K) : Kᵥ) < 1 ↔ a ∈ v.asIdeal
  rw [v.valuedAdicCompletion_eq_valuation', v.valuation_lt_one_iff_mem]

theorem reduction_surjective : Function.Surjective (reduction (K := K) v) := by
  intro x
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := Oᵥ) x
  let bK : Kᵥ := b
  have hb : Valued.v bK ≤ 1 := b.property
  let w : Valuation Kᵥ ℤᵐ⁰ := Valued.v
  have nb : {z : Kᵥ | w (z - bK) < 1} ∈ 𝓝 bK :=
    Valued.mem_nhds.mpr ⟨1, fun z hz => by
      change w.restrict (z - bK) < (1 : _) at hz
      change w (z - bK) < 1
      simpa only [Valuation.restrict_lt_iff_lt_embedding, map_one] using hz⟩
  obtain ⟨k, hk⟩ := (v.denseRange_algebraMap (K := K)).mem_nhds nb
  have hk' : w (algebraMap K Kᵥ k - bK) < 1 := hk
  have hku : v.valuation K k ≤ 1 := by
    rw [← v.valuedAdicCompletion_eq_valuation' k]
    calc
      w (algebraMap K Kᵥ k) = w ((algebraMap K Kᵥ k - bK) + bK) := by
        rw [sub_add_cancel]
      _ ≤ max (w (algebraMap K Kᵥ k - bK)) (w bK) := w.map_add _ _
      _ ≤ 1 := max_le hk'.le hb
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hku 1
  have hka : w (algebraMap K Kᵥ (algebraMap A K a) - algebraMap K Kᵥ k) < 1 := by
    rw [← map_sub]
    change Valued.v (algebraMap K Kᵥ (algebraMap A K a - k)) < 1
    rw [← v.valuedAdicCompletion_eq_valuation'] at ha
    exact ha
  refine ⟨a, ?_⟩
  rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  apply (mem_maximal_iff (K := K) v _).mpr
  change w (algebraMap K Kᵥ (algebraMap A K a) - bK) < 1
  calc
    _ = w ((algebraMap K Kᵥ (algebraMap A K a) - algebraMap K Kᵥ k) +
        (algebraMap K Kᵥ k - bK)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := w.map_add _ _
    _ < 1 := max_lt hka hk'

/-- The norm computed in the finite unramified extension is the residue
    cardinality of this actual local field, through its canonical reduction. -/
def residueEquiv : (A ⧸ v.asIdeal) ≃+* κᵥ :=
  (Ideal.quotEquivOfEq (reduction_kernel (K := K) v).symm).trans
    (RingEquiv.ofBijective (RingHom.kerLift (reduction (K := K) v))
      ⟨RingHom.kerLift_injective _, fun x => by
        obtain ⟨a, ha⟩ := reduction_surjective (K := K) v x
        exact ⟨Ideal.Quotient.mk _ a, ha⟩⟩)

theorem residue_card_eq [Fintype κᵥ] :
    Nat.card (A ⧸ v.asIdeal) = Fintype.card κᵥ :=
  (Nat.card_congr (residueEquiv (K := K) v).toEquiv).trans Nat.card_eq_fintype_card

#print axioms reduction_kernel
#print axioms reduction_surjective
#print axioms residueEquiv
#print axioms residue_card_eq

end LiftingAudit.AdicPrimeNorm
