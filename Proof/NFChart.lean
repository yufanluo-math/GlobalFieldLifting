module

public import FramedArtinCore433
public import ReindexedSpecialFibreArcDirect433

@[expose] public section


/-! A framed chart consists of a representing object, an integral
presentation of the expected dimension, and one surviving Jacobian minor
on one arc. It imposes no property of the other components. -/
noncomputable section
namespace LiftingCharZero.PadicFixedDeterminant
open Matrix MvPowerSeries LiftingCharZero.FormalArc
open scoped MvPowerSeries.WithPiTopology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {W k B G n σ : Type} [CommRing W] [TopologicalSpace W] [Field k]
    [CommRing B] [IsLocalRing B] [Algebra W B] [TopologicalSpace B]
    [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n] [Fintype σ]
    {r d : ℕ}

/-- The reindexed equations are the integral equations of the presentation. -/
def TransverseReduction {D : Type} [CommRing D] (red : D →+* k)
    (F : Fin r → MvPowerSeries σ D) : Prop :=
  ∃ (columns : Fin r ↪ σ) (l : Type) (_ : Field l) (_ : Finite l)
    (ι : k →+* l) (x : (Fin r ⊕ {i : σ // i ∉ Set.range columns}) → PowerSeries l),
    let E (j : Fin r) := renameEquiv D (selectedColumnsEquiv433 columns).symm (F j)
    (∀ i, PowerSeries.constantCoeff (x i) = 0) ∧
    (∀ j, evalAlongArc ι x (MvPowerSeries.map red (E j)) = 0) ∧
    evalAlongArc ι x (MvPowerSeries.map red (selectedJacobianMinor Sum.inl E)) ≠ 0

structure FramedChart (resW : W →+* k) (π : W) (barρ : G →* GL n k) (ψ : G →* Wˣ)
    (r d : ℕ) where
  core : FramedArtinCore433 (R:=B) resW ψ barρ
  uniformizer : RingHom.ker resW = Ideal.span {π}
  evaluate : MvPowerSeries σ W →ₐ[W] B
  evaluateQuotient : Topology.IsQuotientMap evaluate
  residueOfEvaluation : core.residue.comp evaluate.toRingHom =
    resW.comp (MvPowerSeries.constantCoeff (σ:=σ))
  equations : Fin r → MvPowerSeries σ W
  relationIdeal : RingHom.ker evaluate.toRingHom = Ideal.span (Set.range equations)
  arc : TransverseReduction resW equations
  dimension : Fintype.card σ - r = (Fintype.card n ^ 2 - 1) * (d + 1)

namespace FramedChart
variable {resW : W →+* k} {π : W} {barρ : G →* GL n k} {ψ : G →* Wˣ}
  (M : FramedChart (B:=B) (σ:=σ) resW π barρ ψ r d)

abbrev residue := M.core.residue
abbrev universal := M.core.universal.val
theorem universalContinuous : Continuous M.universal := M.core.universal.property.1
theorem universalDeterminant :
    GeneralLinearGroup.det.comp M.universal = (Units.map (algebraMap W B)).comp ψ :=
  M.core.universal.property.2.1
theorem universalReduction : (GeneralLinearGroup.map M.residue).comp M.universal = barρ :=
  M.core.universal.property.2.2

/-- The universal map is the prescribed quotient. -/
theorem presentation [IsTopologicalRing W] :
    ∃ (F : Fin r → MvPowerSeries σ W)
      (e : (MvPowerSeries σ W ⧸ Ideal.span (Set.range F)) ≃ₐ[W] B),
      (∀ f, e (Ideal.Quotient.mk _ f) = M.evaluate f) ∧ Continuous e.symm ∧
        TransverseReduction resW F := by
  let J := Ideal.span (Set.range M.equations)
  have heq : J = RingHom.ker M.evaluate := M.relationIdeal.symm
  let e := (Ideal.quotientEquivAlgOfEq W heq).trans
    (Ideal.quotientKerAlgEquivOfSurjective M.evaluateQuotient.surjective)
  have he (x) : e (Ideal.Quotient.mk J x) = M.evaluate x := by
    unfold e
    rw [AlgEquiv.trans_apply,Ideal.quotientEquivAlgOfEq_mk,
      Ideal.quotientKerAlgEquivOfSurjective_mk]
  refine ⟨M.equations,e,he,M.evaluateQuotient.continuous_iff.mpr ?_,M.arc⟩
  have h : (e.symm : B → (MvPowerSeries σ W ⧸ J)) ∘ M.evaluate = Ideal.Quotient.mk J := by
    funext x
    change e.symm (M.evaluate x) = _
    rw [← he,AlgEquiv.symm_apply_apply]
  rw [h]
  exact (QuotientRing.isOpenQuotientMap_mk J).continuous

#print axioms presentation
end FramedChart
end LiftingCharZero.PadicFixedDeterminant
end
