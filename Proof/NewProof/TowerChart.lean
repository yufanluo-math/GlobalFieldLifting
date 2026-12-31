module

public import NewProof.Framed
public import NewProof.LocalPadic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Base change of the analytic chart at a specified point. This
keeps the center after ramification, instead of choosing an unrelated
smooth point of the higher ring. -/
noncomputable section
namespace NewProof.Tower
open MvPowerSeries IsLocalRing Matrix LiftingCharZero.PadicFixedDeterminant LiftingAudit
open NewProof.Framed
open scoped MvPowerSeries.WithPiTopology Topology Classical Padic
variable {p : ℕ} [Fact p.Prime] {k G n : Type} [Field k]
    [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n]
    {β : G →* GL n k}
local notation "W" => WittVector p k

section Algebra
variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    [TopologicalSpace R] [TopologicalSpace S]

theorem extend_lifts {inc : W →+* R} {j : k →+* ResidueField R}
    {U : G →* GL n R}
    (hu : Lifts β j ((Units.map inc.toMonoidHom).comp (teichDet p β)) U)
    (f : R →+* S) (cf : Continuous f) (e : ResidueField R →+* ResidueField S)
    (ef : (residue S).comp f = e.comp (residue R)) :
    Lifts β (e.comp j) ((Units.map (f.comp inc).toMonoidHom).comp (teichDet p β))
      (transportRep f U) := by
  refine ⟨transport_continuous hu.1 cf,?_,?_⟩
  · apply MonoidHom.ext
    intro g
    change GeneralLinearGroup.det (GeneralLinearGroup.map f (U g)) = _
    rw [GeneralLinearGroup.map_det,← MonoidHom.comp_apply GeneralLinearGroup.det U,hu.2.1]
    rfl
  · apply MonoidHom.ext
    intro g
    change GeneralLinearGroup.map (residue S) (GeneralLinearGroup.map f (U g)) = _
    rw [← MonoidHom.comp_apply,← GeneralLinearGroup.map_comp,ef,
      GeneralLinearGroup.map_comp,MonoidHom.comp_apply]
    rw [← MonoidHom.comp_apply (GeneralLinearGroup.map (residue R)) U,hu.2.2]
    rfl
end Algebra

variable {K K' : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField K'] [IsUltrametricDist K'] [CompleteSpace K']
    [IsDiscreteValuationRing (ultrametricIntegralRing433 K')]
    [Finite (ResidueField (ultrametricIntegralRing433 K'))]
    [UniformSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
    [IsUniformAddGroup (WittVector p k)]
    {B υ : Type} [CommRing B] [IsLocalRing B]
    [Algebra (WittVector p k) B] [TopologicalSpace B] [ContinuousInv G]
    [Fintype υ] {T : Finset G} {b d : ℕ}
local notation "O" => ultrametricIntegralRing433 K
local notation "O₁" => ultrametricIntegralRing433 K'
local notation "P" => MvPowerSeries (Coord T n) W

theorem extend_chart (M : EntryChart (B := B) p β T b d)
    (F : Fin b → P) (u : (P ⧸ Ideal.span (Set.range F)) ≃ₐ[W] B)
    (he : ∀ x, u (Ideal.Quotient.mk _ x) = M.chart.evaluate x)
    (s : (Fin b ⊕ υ) ≃ Coord T n)
    (inc : W →+* O) (ci : Continuous inc)
    (j : k →+* ResidueField O) (hj : (residue O).comp inc = j.comp WittVector.constantCoeff)
    (a : (Fin b ⊕ υ) → O) (ha : ∀ i, ‖a i‖ < 1)
    (hz : ∀ i, eval₂ inc a (renameEquiv W s.symm (F i)) = 0)
    (hm : eval₂ inc a (formalSelectedJacobianDet (fun i => renameEquiv W s.symm (F i))) ≠ 0)
    (φ : B →+* O) (hev : ∀ x, φ (M.chart.evaluate x) = eval₂ inc (a ∘ s.symm) x)
    (hρ : Lifts β j ((Units.map inc.toMonoidHom).comp (teichDet p β))
      (transportRep φ M.chart.universal))
    (f : O →+* O₁) (hf : Function.Injective f) (cf : Continuous f)
    (e : ResidueField O →+* ResidueField O₁)
    (ef : (residue O₁).comp f = e.comp (residue O))
    (hi : IsAdic (maximalIdeal O₁)) :
    Nonempty (EntryParameters (O₁).subtype β (e.comp j)
      ((Units.map (f.comp inc).toMonoidHom).comp (teichDet p β))
      T υ (transportRep f (transportRep φ M.chart.universal))) := by
  have ht : (residue O₁).comp (f.comp inc) = (e.comp j).comp WittVector.constantCoeff := by
    rw [← RingHom.comp_assoc,ef,RingHom.comp_assoc,hj,RingHom.comp_assoc]
  have small (i) : ‖(f ∘ a) i‖ < 1 := by
    apply (mem_integral_maximalIdeal_iff_norm_lt_one _).mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change ((residue O₁).comp f) (a i) = 0
    rw [ef,RingHom.comp_apply,
      show residue O (a i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
        ((mem_integral_maximalIdeal_iff_norm_lt_one _).mpr (ha i)),map_zero]
  have hpow := MvPowerSeries.comp_eval₂ ci (hasEval_of_norm_lt_one a ha) cf
  have hz' (i) : eval₂ (f.comp inc) (f ∘ a) (renameEquiv W s.symm (F i)) = 0 := by
    rw [← hpow,Function.comp_apply,hz,map_zero]
  have hm' : eval₂ (f.comp inc) (f ∘ a)
      (formalSelectedJacobianDet (fun i => renameEquiv W s.symm (F i))) ≠ 0 := by
    rw [← hpow,Function.comp_apply]
    exact fun h => hm (hf (h.trans (map_zero _).symm))
  have hχ := selected_formal_analytic_chart_of_nonzero_minor433
    (f.comp inc) (cf.comp ci) _ _ small hz' hm'
  have evals (x : P) : (f.comp φ) (M.chart.evaluate x) =
      eval₂ (f.comp inc) ((f ∘ a) ∘ s.symm) x := by
    rw [RingHom.comp_apply,hev]
    exact congrFun (MvPowerSeries.comp_eval₂ ci
      (hasEval_of_norm_lt_one (a ∘ s.symm) (fun i => ha _)) cf) x
  exact neighborhood M F u he s (f.comp inc) (cf.comp ci) ht hi _ small hχ
    (f.comp φ) evals (extend_lifts hρ f cf e ef)

#print axioms extend_chart
end NewProof.Tower
end
