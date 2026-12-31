module

public import NFBridge_BIPUniversalSpecialization433
public import ReindexedSpecialFibreArcDirect433
public import WittArcAtPrescribedCyclotomicDepth433
public import SpectralResidueAndChart433
public import Mathlib.NumberTheory.Padics.PadicNumbers

@[expose] public section


noncomputable section

open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology Topology Classical

namespace LiftingAudit

open Matrix MvPowerSeries IsLocalRing RingTheory.Sequence
open LiftingCharZero.PadicFixedDeterminant LiftingCharZero.FormalArc

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℕ} [Fact p.Prime] {k B G n σ : Type}
variable [Field k] [Finite k] [CharP k p]
variable [UniformSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
variable [IsUniformAddGroup (WittVector p k)]
variable [CommRing B] [IsLocalRing B] [Algebra (WittVector p k) B] [TopologicalSpace B]
variable [Group G] [TopologicalSpace G] [ContinuousInv G] [Fintype n] [DecidableEq n] [Fintype σ]
variable {r d : ℕ} {barρ : G →* GL n k} {ψ : G →* (WittVector p k)ˣ}

local notation "W" => WittVector p k
local notation "resW" => (WittVector.constantCoeff : W →+* k)

set_option Elab.async false

variable (M : FramedChart (B := B) (σ := σ)
  (WittVector.constantCoeff : WittVector p k →+* k) (p : WittVector p k) barρ ψ r d)

/-- Actual arc evaluation commutes with enlarging the coefficient field. -/
private theorem evalAlongArc_map_common433 {k l K σ : Type*} [Field k] [Field l] [Field K] [Finite σ]
    (i : k →+* l) (j : l →+* K) (x : σ → PowerSeries l)
    (hx : ∀ v, PowerSeries.constantCoeff (x v) = 0) (f : MvPowerSeries σ k) :
    PowerSeries.map j (evalAlongArc i x f) =
      evalAlongArc (j.comp i) (fun v => PowerSeries.map j (x v)) f := by
  let : UniformSpace k := ⊥
  let : UniformSpace l := ⊥
  let : UniformSpace K := ⊥
  let : DiscreteUniformity k := ⟨rfl⟩
  let : DiscreteUniformity l := ⟨rfl⟩
  let : DiscreteUniformity K := ⟨rfl⟩
  let E := PowerSeries.map j
  let c := PowerSeries.C.comp i
  have hc : Continuous c := continuous_of_discreteTopology
  have hE : Continuous E := by
    apply continuous_pi
    intro d
    change Continuous fun g : MvPowerSeries Unit l => MvPowerSeries.coeff d (MvPowerSeries.map j g)
    simp only [MvPowerSeries.coeff_map]
    exact (continuous_of_discreteTopology (f := j)).comp
      (MvPowerSeries.WithPiTopology.continuous_coeff l d)
  have ha : MvPowerSeries.HasEval x := by
    refine ⟨fun a => PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (hx a), ?_⟩
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  have hcoeff : E.comp c = PowerSeries.C.comp (j.comp i) := by
    apply RingHom.ext
    intro a
    exact PowerSeries.map_C j (i a)
  have h := congrFun (MvPowerSeries.comp_eval₂ hc ha hE) f
  rw [hcoeff] at h
  exact h

/-- At a fixed supplied level and coefficient field, retain the
literal coefficient algebra, selected formal chart, and original frame. -/
def wittActualCyclotomicSpectralPoint433
    (F : Fin r → MvPowerSeries σ W) (columns : Fin r ↪ σ)
    {L : Type} [Field L] [Finite L] [CharP L p] (jL : k →+* L)
    (E : Type) [Field E] [Algebra (wittBaseField p L) E]
    [Module.Finite (wittBaseField p L) E] (ζ : E) : Prop :=
  let Eᵥ := WittFiniteSpectralCarrier433 p L E
  let O := ultrametricIntegralRing433 Eᵥ
  let T := ResidueField O
  let inc₁ := wittFiniteExtension_integerMap433 p L E
  let inc := inc₁.comp (WittVector.map jL)
  let τ := {i : σ // i ∉ Set.range columns}
  let reindex := selectedColumnsEquiv433 columns
  let F₀ (i : Fin r) := renameEquiv W reindex.symm (F i)
  (letI : Algebra (WittVector p L) E := wittAlgebraOfExtension p L E;
    O = (Algebra.adjoin (WittVector p L) ({ζ - 1} : Set E)).toSubring) ∧
  ∃ (π : O) (b : (Fin r ⊕ τ) → O) (secL : L →+* T) (φ : B →+* O),
    (π : Eᵥ) = (ζ - 1 : E) ∧ (∀ i, b i ∈ Ideal.span ({π} : Set O)) ∧
    (∀ i, ‖b i‖ < 1) ∧ (∀ i, eval₂ inc b (F₀ i) = 0) ∧
    eval₂ inc b (formalSelectedJacobianDet F₀) ≠ 0 ∧
    HasSelectedFormalAnalyticChart433 inc F₀ b ∧
    (IsLocalRing.residue O).comp inc₁ = secL.comp WittVector.constantCoeff ∧
    (IsLocalRing.residue O).comp inc = (secL.comp jL).comp resW ∧
    Continuous φ ∧ φ.comp (algebraMap W B) = inc ∧
    (IsLocalRing.residue O).comp φ = (secL.comp jL).comp M.residue ∧
    (∀ f, φ (M.evaluate f) = eval₂ inc (b ∘ reindex.symm) f) ∧
    let ρ := (GeneralLinearGroup.map φ).comp M.universal
    Continuous ρ ∧ GeneralLinearGroup.det.comp ρ = (Units.map inc).comp ψ ∧
      (GeneralLinearGroup.map (IsLocalRing.residue O)).comp ρ =
        (GeneralLinearGroup.map (secL.comp jL)).comp barρ

omit [Finite k] [CharP k p] in
/-- One transverse arc selects a finite coefficient extension. In any
further extension of this residue field the original fixed-determinant
deformation has spectral points over all sufficiently high chosen
cyclotomic levels, with the selected point and frame retained. -/
theorem chartSpectralPoints_atAllHighLevels
    (hW : IsAdic (Ideal.span ({(p : W)} : Set W))) :
    ∃ (F : Fin r → MvPowerSeries σ W)
      (e : (MvPowerSeries σ W ⧸ Ideal.span (Set.range F)) ≃ₐ[W] B)
      (columns : Fin r ↪ σ) (l : Type) (_ : Field l) (_ : Finite l) (j : k →+* l),
      let τ := {i : σ // i ∉ Set.range columns}
      (∀ f, e (Ideal.Quotient.mk _ f) = M.evaluate f) ∧
      Fintype.card τ = (Fintype.card n ^ 2 - 1) * (d + 1) ∧
      ∀ (L : Type) [Field L] [Finite L] [CharP L p] (i : l →+* L),
        ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
          ∀ (E : Type) [Field E] [CharZero E] [Algebra (wittBaseField p L) E]
            [Module.Finite (wittBaseField p L) E],
            ∀ (ζ : E), IsPrimitiveRoot ζ (p ^ (s + 1)) →
              (letI : Algebra (WittVector p L) E := wittAlgebraOfExtension p L E;
                integralClosure (WittVector p L) E =
                  Algebra.adjoin (WittVector p L) ({ζ - 1} : Set E)) →
              wittActualCyclotomicSpectralPoint433 M F columns (i.comp j) E ζ := by
  classical
  obtain ⟨F,e,he,hEc,columns,l,il,ifin,j,a,ha,hsolve,hdet⟩ := M.presentation
  let : Field l := il
  let : Finite l := ifin
  let τ := {i : σ // i ∉ Set.range columns}
  let reindex := selectedColumnsEquiv433 columns
  let F₀ (i : Fin r) := renameEquiv W reindex.symm (F i)
  have hdim : Fintype.card τ = (Fintype.card n ^ 2 - 1) * (d + 1) := by
    rw [← M.dimension]
    have h : Fintype.card σ = r + Fintype.card τ := by
      simpa only [Fintype.card_sum, Fintype.card_fin] using (Fintype.card_congr reindex).symm
    rw [h, Nat.add_sub_cancel_left]
  refine ⟨F, e, columns, l, il, ifin, j, he, hdim, ?_⟩
  intro L _ _ _ i
  let jL := i.comp j
  let aL := fun v => PowerSeries.map i (a v)
  have haL (v) : PowerSeries.constantCoeff (aL v) = 0 := by
    change MvPowerSeries.constantCoeff (MvPowerSeries.map i (a v)) = 0
    rw [MvPowerSeries.constantCoeff_map]
    exact (congrArg i (ha v)).trans (map_zero i)
  have hsolveL (u) : evalAlongArc jL aL (MvPowerSeries.map resW (F₀ u)) = 0 := by
    rw [← evalAlongArc_map_common433 j i a ha, hsolve u, map_zero]
  have hdetL : evalAlongArc jL aL (MvPowerSeries.map resW (formalSelectedJacobianDet F₀)) ≠ 0 := by
    rw [← evalAlongArc_map_common433 j i a ha]
    exact fun h => hdet ((PowerSeries.map_injective i i.injective) (h.trans (map_zero _).symm))
  obtain ⟨N, hN⟩ := witt_arc_at_prescribed_cyclotomic_depth433 hW jL aL haL F₀ hsolveL hdetL
  refine ⟨N, ?_⟩
  intro s hs E _ _ _ _ ζ hζ hgen
  unfold wittActualCyclotomicSpectralPoint433
  intro Eᵥ O T _ _ _ _ _
  obtain ⟨π, b, hπ, hmem, hb, hzero, hminor⟩ := hN s hs E ζ hζ
  refine ⟨witt_cyclotomic_spectral_ring_is_actual_adjoin433 E (ζ - 1) hgen, ?_⟩
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  let red := IsLocalRing.residue O
  let W₁ := WittVector p L
  let : WithIdeal W₁ := ⟨Ideal.span ({(p : W₁)} : Set W₁)⟩
  have hW₁ : IsAdic (Ideal.span ({(p : W₁)} : Set W₁)) := rfl
  let inc₁ := wittFiniteExtension_integerMap433 p L E
  let inc := inc₁.comp (WittVector.map jL)
  have hinc : Continuous inc := (wittFiniteExtension_integerMap_continuous433 p L E hW₁).comp
    (continuous_wittMap_of_isAdic433 jL hW hW₁)
  have hpO : (p : O) ∈ maximalIdeal O :=
    (mem_integral_maximalIdeal_iff_norm_lt_one _).mpr (wittFiniteExtension_norm_prime_lt_one433 p L E)
  obtain ⟨sec₁, hsec₁⟩ := actual_witt_coefficient_section433 inc₁ (maximalIdeal O) hpO
  let sec := sec₁.comp jL
  have hsec : red.comp inc = sec.comp resW := by
    apply RingHom.ext
    intro w
    have h := DFunLike.congr_fun hsec₁ (WittVector.map jL w)
    change red (inc₁ (WittVector.map jL w)) = sec₁ (WittVector.constantCoeff (WittVector.map jL w)) at h
    change red (inc₁ (WittVector.map jL w)) = sec₁ (jL (WittVector.constantCoeff w))
    rw [WittVector.constantCoeff_apply, ← WittVector.map_coeff]
    exact h
  have hbEval : HasEval b := hasEval_of_norm_lt_one b hb
  have hchart : HasSelectedFormalAnalyticChart433 inc F₀ b :=
    selected_formal_analytic_chart_of_nonzero_minor433 inc hinc F₀ b hb hzero hminor
  let bold := b ∘ reindex.symm
  have hbOldEval : HasEval bold := hasEval_of_norm_lt_one bold (fun i => hb (reindex.symm i))
  have hzOld : ∀ i, eval₂ inc bold (F i) = 0 := by
    intro i
    rw [← eval₂_renameEquiv433 reindex.symm inc hinc b hbEval]
    exact hzero i
  have hredOld : ∀ i, red (bold i) = 0 := by
    intro i
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (mem_integral_maximalIdeal_iff_norm_lt_one _).mpr (hb (reindex.symm i))
  obtain ⟨φ, hc, hφ, hr, hev, hρ, hd, hρr⟩ :=
    chart_specialize_universal M F e he hEc inc hinc bold hbOldEval hzOld red
      spectral_residue_continuous433 sec hsec hredOld
  exact ⟨π, b, sec₁, φ, hπ, hmem, hb, hzero, hminor, hchart, hsec₁, hsec, hc, hφ, hr,
    hev, hρ, hd, hρr⟩

#print axioms wittActualCyclotomicSpectralPoint433
#print axioms chartSpectralPoints_atAllHighLevels

end LiftingAudit
