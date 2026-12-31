module

public import FramedArtinPowerSeriesEvaluations433
public import AdicArtinMapContinuity433
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix IsLocalRing MvPowerSeries

universe u

variable {S k G ι : Type u} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
  [IsTopologicalRing S] [IsLocalRing S] [Field k] [Finite k]
  [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]

/-- For each original generator and matrix entry choose one coefficient
lifting its residual value and freely vary that entry by one formal
variable. The resulting matrix is invertible over the original series
ring, and its Artin evaluations are precisely the given matrix entries. -/
theorem framedGeneratorMatricesOverPowerSeries433
    (rS : S →+* k) (rker : RingHom.ker rS = maximalIdeal S)
    (rsur : Function.Surjective rS) (crS : IsLocallyConstant rS)
    (adic : IsAdic (maximalIdeal S))
    (barρ : G →* GL ι k) (T : Finset G) :
    let σ := T × ι × ι
    ∃ M : T → GL ι (MvPowerSeries σ S),
      ∀ (A : FramedArtinTarget433 rS) (ρ : FramedArtinLift433 A barρ),
        ∃! f : MvPowerSeries σ S →ₐ[S] A.carrier, Continuous f ∧
          A.residue.comp f.toRingHom = rS.comp constantCoeff ∧
          ∀ t : T, GeneralLinearGroup.map f.toRingHom (M t) = ρ.val t.val := by
  classical
  let σ := T × ι × ι
  have h (w : σ) : ∃ x : S, rS x = (barρ w.1.val : Matrix ι ι k) w.2.1 w.2.2 :=
    rsur _
  choose coeff hc using h
  let raw (t : T) : Matrix ι ι (MvPowerSeries σ S) :=
    Matrix.of (fun i j => C (coeff (t, i, j)) + X (t, i, j))
  have hred (t : T) : (raw t).map (rS.comp constantCoeff) = (barρ t.val : Matrix ι ι k) := by
    apply Matrix.ext
    intro i j
    change rS (constantCoeff (C (coeff (t, i, j)) + X (t, i, j))) = _
    rw [map_add constantCoeff, constantCoeff_C, constantCoeff_X, add_zero]
    exact hc (t, i, j)
  have hdet (t : T) : IsUnit (raw t).det := by
    apply isUnit_iff_constantCoeff.mpr
    by_contra hn
    have hmem : constantCoeff (raw t).det ∈ maximalIdeal S := (mem_maximalIdeal _).mpr hn
    have hz : rS (constantCoeff (raw t).det) = 0 :=
      RingHom.mem_ker.mp (rker.symm ▸ hmem)
    change (rS.comp constantCoeff) (raw t).det = 0 at hz
    rw [RingHom.map_det] at hz
    change ((raw t).map (rS.comp constantCoeff)).det = 0 at hz
    rw [hred t] at hz
    exact (barρ t.val).det_ne_zero hz
  let M (t : T) := GeneralLinearGroup.mk'' (raw t) (hdet t)
  refine ⟨M, ?_⟩
  intro A ρ
  let a (w : σ) : A.carrier :=
    (ρ.val w.1.val : Matrix ι ι A.carrier) w.2.1 w.2.2 - algebraMap S A.carrier (coeff w)
  have ha (w : σ) : a w ∈ maximalIdeal A.carrier := by
    rw [← A.ker_residue, RingHom.mem_ker]
    change A.residue ((ρ.val w.1.val : Matrix ι ι A.carrier) w.2.1 w.2.2 -
      algebraMap S A.carrier (coeff w)) = 0
    rw [map_sub, sub_eq_zero]
    have hm := (GeneralLinearGroup.ext_iff _ _).mp
      (DFunLike.congr_fun ρ.property.2 w.1.val) w.2.1 w.2.2
    exact hm.trans ((DFunLike.congr_fun A.scalar_residue (coeff w)).trans (hc w)).symm
  have cs : Continuous (algebraMap S A.carrier) :=
    continuous_adic_to_Artin_of_residue_square433 (algebraMap S A.carrier)
      adic rS A.residue rker A.ker_residue A.scalar_residue
  have same (f : MvPowerSeries σ S →ₐ[S] A.carrier) :
      (∀ t : T, GeneralLinearGroup.map f.toRingHom (M t) = ρ.val t.val) ↔
        (∀ w : σ, f (X w) = a w) := by
    constructor
    · intro eq w
      have hentry := (GeneralLinearGroup.ext_iff _ _).mp (eq w.1) w.2.1 w.2.2
      change f (C (coeff w) + X w) = _ at hentry
      rw [map_add, show f (C (coeff w)) = algebraMap S A.carrier (coeff w) from f.commutes _] at hentry
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hentry)
    · intro eq t
      apply GeneralLinearGroup.ext
      intro i j
      change f (C (coeff (t, i, j)) + X (t, i, j)) = _
      rw [map_add, show f (C (coeff (t, i, j))) = algebraMap S A.carrier (coeff (t, i, j))
        from f.commutes _, eq]
      change _ + (_ - _) = _
      abel
  obtain ⟨f, hf, hu⟩ := framedArtinPowerSeries_evaluation433 rS A a ha cs crS
  exact ⟨f, ⟨hf.1, hf.2.1, (same f).mpr hf.2.2⟩,
    fun g hg => hu g ⟨hg.1, hg.2.1, (same g).mp hg.2.2⟩⟩

#print axioms framedGeneratorMatricesOverPowerSeries433

end LiftingCharZero.PadicFixedDeterminant
