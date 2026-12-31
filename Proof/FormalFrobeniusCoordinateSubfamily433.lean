module

public import FormalFrobeniusDegree433
public import FrobeniusFieldRangeDegree433
public import PrimePowerGeneratingSubfamily433
public import FormalFrobeniusFractionGenerators433
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open IsLocalRing IntermediateField MvPowerSeries RingTheory.Sequence

/-- A subfamily of the original formal variables generates the actual
generic residue field over its Frobenius image. Its size is the number of
original variables minus the length of the regular relation list. -/
theorem exists_formalFrobeniusCoordinateSubfamily433 {k σ : Type*} [Field k] [Fintype σ]
    [DecidableEq σ] {p : ℕ} [ExpChar k p] [PerfectRing k p]
    (hp : p.Prime) (P : Ideal (MvPowerSeries σ k)) [P.IsPrime]
    (rs : List (MvPowerSeries σ k)) (hr : IsRegular (MvPowerSeries σ k) rs)
    (hP : Ideal.ofList rs = P) :
    let K := P.ResidueField
    letI : ExpChar K p := formalLocalizationResidueExpChar433 P
    ∃ t : Finset σ, t.card = Fintype.card σ - rs.length ∧
      adjoin (frobenius K p).fieldRange
        ((fun i : σ => algebraMap (MvPowerSeries σ k ⧸ P) K (Ideal.Quotient.mk P (X i))) ''
          (t : Set σ)) = ⊤ := by
  let K := P.ResidueField
  let : ExpChar K p := formalLocalizationResidueExpChar433 P
  let F := (frobenius K p).fieldRange
  let a (i : σ) : K := algebraMap (MvPowerSeries σ k ⧸ P) K (Ideal.Quotient.mk P (X i))
  have hFullSet : adjoin F (a '' ((Finset.univ : Finset σ) : Set σ)) = ⊤ := by
    rw [Finset.coe_univ, Set.image_univ]
    exact adjoin_formalVariable_images_over_frobenius433 (p := p) (L := K) P
  obtain ⟨t, _, hgen, hdeg⟩ :=
    exists_subfamily_adjoin_degree_prime_pow433 (F := F) hp a
      (fun i => primePower_mem_frobenius_image_algebraMap433 (p := p) (a i)) Finset.univ
  have htop : adjoin F (a '' (t : Set σ)) = ⊤ := hgen.trans hFullSet
  have hpow : p ^ t.card = p ^ (Fintype.card σ - rs.length) := by
    rw [← hdeg, htop, IntermediateField.finrank_top', finrank_frobenius_fieldRange433]
    exact (formalPrimeFrobeniusDegree433 hp P rs hr hP).2.1
  refine ⟨t, le_antisymm ?_ ?_, htop⟩
  · exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (le_of_eq hpow)
  · exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (le_of_eq hpow.symm)

#print axioms exists_formalFrobeniusCoordinateSubfamily433

end LiftingCharZero.PadicFixedDeterminant
