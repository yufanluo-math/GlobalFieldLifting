module

public import NewProof.FramedChart
public import NewProof.FramedActualZero
public import NFBridge_BIPUniversalSpecialization433
public import SpectralResidueAndChart433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Integral lifts are exactly the small solutions

The specialization direction uses the chart theorem on Artin points.
For the other direction the full fixed-determinant functor is used.
The comparison of field and integral evaluation follows
NFBridge_OriginalUniversalMatrixSeriesOnTheSameFramedChart433.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries IsLocalRing Matrix LiftingCharZero.PadicFixedDeterminant LiftingAudit
open scoped MvPowerSeries.WithPiTopology Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
local notation "O" => ultrametricIntegralRing433 K
local notation "incl" => Subring.subtype (ultrametricIntegralRing433 K)

theorem field_eval {W α : Type} [CommRing W] [UniformSpace W] [IsTopologicalRing W]
    [IsUniformAddGroup W] (inc : W →+* O) (hinc : Continuous inc)
    (b : α → O) (hb : HasEval b) (f : MvPowerSeries α W) :
    incl (eval₂ inc b f) =
      fieldFormalEvaluation (MvPowerSeries.map ((incl).comp inc) f) (fun j => (b j : K)) := by
  calc
    _ = incl (eval₂ (RingHom.id O) b (MvPowerSeries.map inc f)) := by
      rw [eval₂_map_source433 inc (RingHom.id O) hinc continuous_id _ hb,RingHom.id_comp]
    _ = fieldFormalEvaluation (MvPowerSeries.map incl (MvPowerSeries.map inc f))
        (fun j => (b j : K)) :=
      fieldFormalEvaluation_agrees_with_integral_eval incl continuous_subtype_val b hb _
    _ = _ := by rw [MvPowerSeries.map_map]

variable {p : ℕ} [Fact p.Prime] {k G n B α : Type} [Field k]
    [UniformSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
    [IsUniformAddGroup (WittVector p k)] [CommRing B] [IsLocalRing B]
    [Algebra (WittVector p k) B] [TopologicalSpace B]
    [Group G] [TopologicalSpace G] [Fintype n] [DecidableEq n] [Fintype α]
    {β : G →* GL n k} {T : Finset G} {b d : ℕ}
    (M : EntryChart (B := B) p β T b d)
local notation "W" => WittVector p k
local notation "P" => MvPowerSeries (Coord T n) W
local notation "rW" => (WittVector.constantCoeff : W →+* k)

def equations (F : Fin b → P) (e : α ≃ Coord T n) (inc : W →+* O)
    (z : α → K) (i : Fin b) :=
  fieldFormalEvaluation (MvPowerSeries.map ((incl).comp inc) (renameEquiv W e.symm (F i))) z

def offset (e : α ≃ Coord T n) (inc : W →+* O) : α → K :=
  fun i => incl (inc (M.lifts (e i)))

variable (F : Fin b → MvPowerSeries (Coord T n) (WittVector p k))
    (u : (MvPowerSeries (Coord T n) (WittVector p k) ⧸ Ideal.span (Set.range F)) ≃ₐ[WittVector p k] B)
    (he : ∀ f, u (Ideal.Quotient.mk _ f) = M.chart.evaluate f)
    (e : α ≃ Coord T n) (inc : WittVector p k →+* ultrametricIntegralRing433 K) (hinc : Continuous inc)
    {j : k →+* ResidueField (ultrametricIntegralRing433 K)}
    (hs : (residue (ultrametricIntegralRing433 K)).comp inc = j.comp WittVector.constantCoeff)

include hinc in
omit [Group G] [TopologicalSpace G] [DecidableEq n] [Fintype α] in
theorem read_equation (a : α → O) (ha : HasEval a) (i : Fin b) :
    incl (eval₂ inc (a ∘ e.symm) (F i)) =
      equations F e inc (fun k => (a k : K)) i := by
  rw [← eval₂_renameEquiv433 e.symm inc hinc a ha]
  exact field_eval inc hinc a ha _

include he hs hinc in
theorem lift_of_small [ContinuousInv G] {z : α → K} (hz : ‖z‖ < 1) (hz' : equations F e inc z = 0) :
    ∃ ρ, Lifts β j ((Units.map inc.toMonoidHom).comp (teichDet p β)) ρ ∧
      entries incl T ρ ∘ e = z + offset M e inc := by
  have hz₁ := (pi_norm_lt_iff zero_lt_one).mp hz
  let a (i : α) : O := ⟨z i,(hz₁ i).le⟩
  have ha : HasEval a := hasEval_of_norm_lt_one a hz₁
  have eval : HasEval (a ∘ e.symm) :=
    hasEval_of_norm_lt_one _ fun i => hz₁ (e.symm i)
  have hzero (i) : eval₂ inc (a ∘ e.symm) (F i) = 0 :=
    Subtype.coe_injective ((read_equation F e inc hinc a ha i).trans
      ((congrFun hz' i).trans (map_zero incl).symm))
  have hred (i) : residue O ((a ∘ e.symm) i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_integral_maximalIdeal_iff_norm_lt_one _).mpr
      (hz₁ (e.symm i)))
  let : TopologicalSpace (ResidueField O) := ⊥
  let : DiscreteTopology (ResidueField O) := ⟨rfl⟩
  obtain ⟨φ,_,_,_,hev,hρ⟩ := chart_specialize_universal M.chart F u he
    (inverse_continuous M.chart.evaluateQuotient u he) inc hinc _ eval hzero (residue O)
    spectral_residue_continuous433 j hs hred
  refine ⟨transportRep φ M.chart.universal,hρ,funext fun i => ?_⟩
  exact (congrArg incl (eval_entries M.entry inc a e φ hev i)).trans (map_add incl _ _)

include he hs hinc in
theorem lift_solves [IsNoetherianRing (ultrametricIntegralRing433 K)]
    [Finite (ResidueField (ultrametricIntegralRing433 K))]
    [IsHausdorff (maximalIdeal (ultrametricIntegralRing433 K)) (ultrametricIntegralRing433 K)]
    (hi : IsAdic (maximalIdeal O)) (ρ : G →* GL n O)
    (hρ : Lifts β j ((Units.map inc.toMonoidHom).comp (teichDet p β)) ρ) :
    equations F e inc (entries incl T ρ ∘ e - offset M e inc) = 0 := by
  let a (i : α) : O := matEntry ρ (e i) - inc (M.lifts (e i))
  have hred (i : α) : residue O (a i) = 0 := by
    have hm : residue O (matEntry ρ (e i)) = j (matEntry β (e i)) :=
      congrArg (fun σ => matEntry σ (e i)) hρ.2.2
    have hc : residue O (inc (M.lifts (e i))) = j (matEntry β (e i)) :=
      (DFunLike.congr_fun hs (M.lifts (e i))).trans (congrArg j (M.red_lifts (e i)))
    unfold a
    rw [map_sub,hm,hc,sub_self]
  have ha (i : α) : ‖a i‖ < 1 := (mem_integral_maximalIdeal_iff_norm_lt_one _).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp (hred i))
  have hm (i : Coord T n) : matEntry ρ i = (a ∘ e.symm) i + inc (M.lifts i) := by
    simp only [Function.comp_apply,a,e.apply_symm_apply,sub_add_cancel]
  have ha' : HasEval (a ∘ e.symm) := hasEval_of_norm_lt_one _ fun i => ha (e.symm i)
  have eqa : entries incl T ρ ∘ e - offset M e inc = fun i => (a i : K) :=
    funext fun i => (map_sub incl _ _).symm
  funext i
  have hf : M.chart.evaluate (F i) = 0 := by
    rw [← he,Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)),map_zero]
  have hz := actual_zero (core_represents M.chart.core) M.chart.evaluateQuotient.continuous
    M.entry hi hinc hs hρ ha' hm hf
  rw [eqa,← read_equation F e inc hinc a (hasEval_of_norm_lt_one a ha) i,hz,map_zero]
  rfl

#print axioms lift_solves
#print axioms lift_of_small
end NewProof.Framed
