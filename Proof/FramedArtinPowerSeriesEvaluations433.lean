module

public import CompactDiagonalQuotientRepresentsAllFramedArtinPoints433
public import ArtinFramedResidualKernelIsPGroup433
public import Mathlib.RingTheory.MvPowerSeries.Evaluation

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology Topology

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix IsLocalRing MvPowerSeries Filter

universe u

variable {S k σ : Type u} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
  [IsTopologicalRing S] [Field k] [Finite k]

omit [IsUniformAddGroup S] [IsTopologicalRing S] in
private theorem continuousSeriesRingHom_ext433 {B : Type*} [CommRing B]
    [TopologicalSpace B] [T2Space B] {f g : MvPowerSeries σ S →+* B}
    (cf : Continuous f) (cg : Continuous g)
    (const : ∀ x : S, f (C x) = g (C x)) (vars : ∀ i : σ, f (X i) = g (X i)) :
    f = g := by
  let inc := MvPolynomial.coeToMvPowerSeries.ringHom (σ := σ) (R := S)
  have hpoly : f.comp inc = g.comp inc := by
    apply MvPolynomial.ringHom_ext
    · intro x
      change f ((MvPolynomial.C x : MvPolynomial σ S) : MvPowerSeries σ S) =
        g ((MvPolynomial.C x : MvPolynomial σ S) : MvPowerSeries σ S)
      rw [MvPolynomial.coe_C, const]
    · intro i
      change f ((MvPolynomial.X i : MvPolynomial σ S) : MvPowerSeries σ S) =
        g ((MvPolynomial.X i : MvPolynomial σ S) : MvPowerSeries σ S)
      rw [MvPolynomial.coe_X, vars]
  exact DFunLike.ext' ((MvPowerSeries.WithPiTopology.denseRange_toMvPowerSeries (σ := σ) (R := S)).equalizer cf cg
    (funext fun p => DFunLike.congr_fun hpoly p))

/-- The original Artin target admits a unique continuous evaluation of
formal variables in its maximal ideal, fixing the coefficient and residue maps. -/
theorem framedArtinPowerSeries_evaluation433 [Finite σ]
    (rS : S →+* k) (A : FramedArtinTarget433 rS) (a : σ → A.carrier)
    (ha : ∀ i, a i ∈ maximalIdeal A.carrier)
    (cS : Continuous (algebraMap S A.carrier))
    (crS : IsLocallyConstant rS) :
    ∃! f : MvPowerSeries σ S →ₐ[S] A.carrier, Continuous f ∧
      A.residue.comp f.toRingHom = rS.comp constantCoeff ∧
      ∀ i, f (X i) = a i := by
  let : IsTopologicalRing A.carrier := inferInstance
  let : UniformSpace A.carrier := IsTopologicalAddGroup.rightUniformSpace A.carrier
  let : IsUniformAddGroup A.carrier := isUniformAddGroup_of_addCommGroup
  let : Finite A.carrier := finite_artinFramedTarget433 A.residue A.ker_residue A.surj_residue
  let : CompleteSpace A.carrier := completeSpace_of_isComplete_univ isCompact_univ.isComplete
  have hm : IsNilpotent (maximalIdeal A.carrier) := by
    rw [← ringJacobson_eq_maximalIdeal, ← Ideal.jacobson_bot]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨N, hN⟩ := hm
  have haEval : HasEval a := by
    constructor
    · intro i
      apply IsNilpotent.isTopologicallyNilpotent
      refine ⟨N, ?_⟩
      have hpow := Ideal.pow_mem_pow (ha i) N
      rw [hN, Ideal.zero_eq_bot] at hpow
      exact Ideal.mem_bot.mp hpow
    · rw [Filter.cofinite_eq_bot]
      exact tendsto_bot
  let ev := eval₂Hom cS haEval
  have ev_scalar (x : S) : ev (C x) = algebraMap S A.carrier x :=
    (congrFun (coe_eval₂Hom cS haEval) (C x)).trans (eval₂_C (algebraMap S A.carrier) a x)
  let f : MvPowerSeries σ S →ₐ[S] A.carrier := { ev with commutes' := ev_scalar }
  have cf : Continuous f := by
    change Continuous ev
    rw [show (ev : MvPowerSeries σ S → A.carrier) = eval₂ (algebraMap S A.carrier) a from
      coe_eval₂Hom cS haEval]
    exact continuous_eval₂ cS haEval
  have hf (i : σ) : f (X i) = a i :=
    (congrFun (coe_eval₂Hom cS haEval) (X i)).trans (eval₂_X (algebraMap S A.carrier) a i)
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  refine ⟨f, ⟨cf, ?_, hf⟩, ?_⟩
  · have cResidue : Continuous A.residue := continuous_of_discreteTopology
    apply continuousSeriesRingHom_ext433 (cResidue.comp cf)
      (crS.continuous.comp (MvPowerSeries.WithPiTopology.continuous_constantCoeff S))
    · intro x
      change A.residue (f (C x)) = rS (constantCoeff (C x : MvPowerSeries σ S))
      rw [show f (C x) = algebraMap S A.carrier x from f.commutes x, constantCoeff_C]
      exact DFunLike.congr_fun A.scalar_residue x
    · intro i
      change A.residue (f (X i)) = rS (constantCoeff (X i : MvPowerSeries σ S))
      rw [hf, constantCoeff_X, map_zero]
      exact RingHom.mem_ker.mp (A.ker_residue.symm ▸ ha i)
  · rintro g ⟨cg, _, hg⟩
    have he : g.toRingHom = f.toRingHom := continuousSeriesRingHom_ext433 cg cf
      (fun x => (g.commutes x).trans (f.commutes x).symm)
      (fun i => (hg i).trans (hf i).symm)
    apply AlgHom.ext
    intro x
    change g.toRingHom x = f.toRingHom x
    exact DFunLike.congr_fun he x

#print axioms framedArtinPowerSeries_evaluation433

end LiftingCharZero.PadicFixedDeterminant
