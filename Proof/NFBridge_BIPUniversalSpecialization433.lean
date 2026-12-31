module

public import NFChart
public import PadicFixedDeterminantSpecialization433

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix MvPowerSeries

variable {W k B G n σ O T : Type}
variable [CommRing W] [UniformSpace W] [IsTopologicalRing W] [IsUniformAddGroup W]
variable [Field k]
variable [CommRing B] [IsLocalRing B] [Algebra W B] [TopologicalSpace B]
variable [Group G] [TopologicalSpace G] [ContinuousInv G] [Fintype n] [DecidableEq n] [Fintype σ]
variable [CommRing O] [UniformSpace O] [IsTopologicalRing O] [IsUniformAddGroup O]
variable [CompleteSpace O] [T2Space O] [IsLinearTopology O O]
variable [CommRing T] [TopologicalSpace T] [T2Space T]

variable {resW : W →+* k} {π : W} {barρ : G →* GL n k} {ψ : G →* Wˣ}
  {r d : ℕ}
variable (M : FramedChart (B := B) (σ := σ) resW π barρ ψ r d)

local notation "Q" => Ideal.Quotient.mk

/-- An actual solution of the lifted equations yields a continuous point
of the actual representing ring. Its universal framed representation has
the specified determinant and reduces to the specified frame. -/
theorem chart_specialize_universal
    (F : Fin r → MvPowerSeries σ W)
    (e : (MvPowerSeries σ W ⧸ Ideal.span (Set.range F)) ≃ₐ[W] B)
    (he : ∀ f, e (Q _ f) = M.evaluate f) (hec : Continuous e.symm)
    (inc : W →+* O) (hinc : Continuous inc)
    (a : σ → O) (ha : HasEval a) (hzero : ∀ j, eval₂ inc a (F j) = 0)
    (red : O →+* T) (hred : Continuous red) (sec : k →+* T)
    (hsec : red.comp inc = sec.comp resW) (haz : ∀ j, red (a j) = 0) :
    ∃ φ : B →+* O, Continuous φ ∧ φ.comp (algebraMap W B) = inc ∧
      red.comp φ = sec.comp M.residue ∧
      (∀ f, φ (M.evaluate f) = eval₂ inc a f) ∧
      let ρ := (GeneralLinearGroup.map φ).comp M.universal
      Continuous ρ ∧ GeneralLinearGroup.det.comp ρ = (Units.map inc).comp ψ ∧
        (GeneralLinearGroup.map red).comp ρ = (GeneralLinearGroup.map sec).comp barρ := by
  let S := specialize inc hinc a ha F hzero
  let φ := S.comp e.symm.toRingHom
  let J := Ideal.span (Set.range F)
  have hquot := (QuotientRing.isOpenQuotientMap_mk J).isQuotientMap
  have hS : Continuous S := specialize_continuous inc hinc a ha F hquot hzero
  have hφ : Continuous φ := hS.comp hec
  have hφc : φ.comp (algebraMap W B) = inc := by
    apply RingHom.ext
    intro w
    have heC : e (Q J (MvPowerSeries.C (σ := σ) (R := W) w)) = algebraMap W B w := (he _).trans (M.evaluate.commutes w)
    change S (e.symm (algebraMap W B w)) = inc w
    rw [← heC, AlgEquiv.symm_apply_apply]
    exact specialize_coeff inc hinc a ha F hzero w
  have hφr : red.comp φ = sec.comp M.residue := by
    apply RingHom.ext
    intro b
    obtain ⟨z, rfl⟩ := e.surjective b
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hres := DFunLike.congr_fun M.residueOfEvaluation f
    have hconst := DFunLike.congr_fun (red_eval_eq_constant inc hinc a ha red hred haz) f
    change M.residue (M.evaluate f) = resW (MvPowerSeries.constantCoeff (σ := σ) (R := W) f) at hres
    change red (eval₂Hom hinc ha f) = (red.comp inc) (MvPowerSeries.constantCoeff (σ := σ) (R := W) f) at hconst
    change red (S (e.symm (e (Q J f)))) = sec (M.residue (e (Q J f)))
    rw [AlgEquiv.symm_apply_apply, he, hres, specialize_mk, ← coe_eval₂Hom hinc ha, hconst, hsec]
    rfl
  refine ⟨φ, hφ, hφc, hφr, ?_,
    map_representation_continuous φ hφ M.universal M.universalContinuous, ?_, ?_⟩
  · intro f
    change S (e.symm (M.evaluate f)) = _
    rw [← he f, AlgEquiv.symm_apply_apply]
    exact specialize_mk inc hinc a ha F hzero f
  · rw [map_representation_determinant φ M.universal _ M.universalDeterminant]
    apply MonoidHom.ext
    intro g
    change Units.map φ.toMonoidHom (Units.map (algebraMap W B).toMonoidHom (ψ g)) =
      Units.map inc.toMonoidHom (ψ g)
    apply Units.ext
    exact DFunLike.congr_fun hφc (ψ g).val
  · rw [map_representation_comp, hφr, ← map_representation_comp, M.universalReduction]

#print axioms chart_specialize_universal

end LiftingCharZero.PadicFixedDeterminant
