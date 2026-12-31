module

public import WittArcCoefficientTransfer433
public import WittCyclotomicField433

@[expose] public section


noncomputable section

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology Topology

namespace LiftingAudit

open LiftingCharZero.PadicFixedDeterminant LiftingCharZero.FormalArc MvPowerSeries

set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℕ} [Fact p.Prime] {k l σ τ : Type}
variable [Field k] [Field l] [Finite l] [CharP l p] [Fintype σ] [DecidableEq σ] [Fintype τ]
variable [UniformSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
variable [IsUniformAddGroup (WittVector p k)]

local notation "W₀" => WittVector p k
local notation "W₁" => WittVector p l
local notation "r₀" => (WittVector.constantCoeff : W₀ →+* k)
local notation "r₁" => (WittVector.constantCoeff : W₁ →+* l)

/-- Over an actual finite Witt fraction-field extension, a transverse arc
gives an exact zero of the original equations with nonzero original
formal minor. The original Witt coefficient map is the actual composite. -/
theorem witt_arc_to_cyclotomic_point433
    (hW : IsAdic (Ideal.span ({(p : W₀)} : Set W₀)))
    (j : k →+* l) (a : (σ ⊕ τ) → PowerSeries l)
    (ha : ∀ i, PowerSeries.constantCoeff (a i) = 0)
    (F : σ → MvPowerSeries (σ ⊕ τ) W₀)
    (hsolves : ∀ i, evalAlongArc j a (MvPowerSeries.map r₀ (F i)) = 0)
    (hdet : evalAlongArc j a (MvPowerSeries.map r₀ (formalSelectedJacobianDet F)) ≠ 0) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra (wittBaseField p l) E)
      (_ : Module.Finite (wittBaseField p l) E),
      let Eᵥ := WittFiniteSpectralCarrier433 p l E
      let O := ultrametricIntegralRing433 Eᵥ
      let inc := (wittFiniteExtension_integerMap433 p l E).comp (WittVector.map j)
      ∃ b : (σ ⊕ τ) → O, (∀ i, ‖b i‖ < 1) ∧
        (∀ i, eval₂ inc b (F i) = 0) ∧
        eval₂ inc b (formalSelectedJacobianDet F) ≠ 0 := by
  let : WithIdeal W₁ := ⟨Ideal.span ({(p : W₁)} : Set W₁)⟩
  let : UniformSpace l := ⊥
  let : DiscreteUniformity l := ⟨rfl⟩
  let : DiscreteTopology l := ⟨rfl⟩
  have hW₁ : IsAdic (Ideal.span ({(p : W₁)} : Set W₁)) := rfl
  let F₁ (i : σ) := MvPowerSeries.map (WittVector.map j) (F i)
  have hres : Continuous r₁ := actual_witt_residue_continuous433 hW₁
  have hC : Continuous (PowerSeries.C : l →+* PowerSeries l) :=
    PowerSeries.WithPiTopology.continuous_C
  have hEval : HasEval a := by
    refine ⟨fun i => PowerSeries.WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (ha i), ?_⟩
    rw [Filter.cofinite_eq_bot]
    exact Filter.tendsto_bot
  obtain ⟨hF₁, hΔ₁⟩ := witt_arc_hensel_conditions433 j a ha F hsolves hdet
  have hArc (g : MvPowerSeries (σ ⊕ τ) W₁) :
      eval₂ (PowerSeries.C.comp r₁) a g =
        evalAlongArc (RingHom.id l) a (MvPowerSeries.map r₁ g) := by
    rw [← eval₂_map_source433 r₁ PowerSeries.C hres hC a hEval g]
    simp only [evalAlongArc, RingHom.comp_id]
  have hsolves₁ (i : σ) : eval₂ (PowerSeries.C.comp r₁) a (F₁ i) = 0 :=
    (hArc _).trans (hF₁ i)
  have hdet₁ : eval₂ (PowerSeries.C.comp r₁) a (formalSelectedJacobianDet F₁) ≠ 0 :=
    fun h => hΔ₁ ((hArc _).symm.trans h)
  let m := (eval₂ (PowerSeries.C.comp r₁) a (formalSelectedJacobianDet F₁)).order.toNat
  let N := 2 * m
  obtain ⟨E, iE, iC, iA, iF, z, hz, _⟩ := exists_actual_witt_cyclotomic_field433 p l N
  let : Field E := iE
  let : CharZero E := iC
  let : Algebra (wittBaseField p l) E := iA
  let : Module.Finite (wittBaseField p l) E := iF
  let Eᵥ := WittFiniteSpectralCarrier433 p l E
  let O := ultrametricIntegralRing433 Eᵥ
  let inc₁ := wittFiniteExtension_integerMap433 p l E
  let ζ : Eᵥ := (z + 1 : E)
  have hz' : IsPrimitiveRoot ζ (p ^ (N + 1)) := hz
  obtain ⟨π, x, c, hπ, hzero, hmem, hnorm, _⟩ :=
    actual_witt_finite_spectral_arc433 p l E hW₁ N ζ hz' a ha F₁ hsolves₁ hdet₁ le_rfl
  have hp : p.Prime := Fact.out
  have he : (p ^ (N + 1)).totient ≠ 0 := (Nat.totient_pos.mpr (pow_pos hp.pos _)).ne'
  have hπnorm : ‖π‖ ^ (p ^ (N + 1)).totient = ‖(p : Eᵥ)‖ := by
    change ‖(π : Eᵥ)‖ ^ (p ^ (N + 1)).totient = _
    rw [hπ]
    exact norm_primitive_prime_power_sub_one_totient p N ζ hz'
  have hπpos : 0 < ‖π‖ := by
    by_contra! h
    have h0 : ‖π‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0, zero_pow he] at hπnorm
    exact (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) hπnorm.symm
  have hπlt : ‖π‖ < 1 := by
    by_contra! h
    exact (wittFiniteExtension_norm_prime_lt_one433 p l E).not_ge (hπnorm ▸ one_le_pow₀ h)
  let b := Sum.elim x c
  have hb (i) : ‖b i‖ < 1 :=
    ((mem_integral_span_singleton_iff_norm_le π (b i)).mp (hmem i)).trans_lt hπlt
  have hbEval : HasEval b := hasEval_of_norm_lt_one b hb
  have incCont : Continuous inc₁ := wittFiniteExtension_integerMap_continuous433 p l E hW₁
  have jCont : Continuous (WittVector.map (p := p) j) :=
    continuous_wittMap_of_isAdic433 j hW hW₁
  have hchange (g : MvPowerSeries (σ ⊕ τ) W₀) :
      eval₂ inc₁ b (MvPowerSeries.map (WittVector.map j) g) =
        eval₂ (inc₁.comp (WittVector.map j)) b g :=
    eval₂_map_source433 (WittVector.map j) inc₁ jCont incCont b hbEval g
  refine ⟨E, iE, iC, iA, iF, b, hb, fun i => ?_, ?_⟩
  · rw [← hchange]
    exact hzero i
  · rw [← hchange, map_formalSelectedJacobianDet433]
    apply norm_pos_iff.mp
    rw [show ‖eval₂ inc₁ b (formalSelectedJacobianDet F₁)‖ =
      ‖π‖ ^ m from hnorm]
    exact pow_pos hπpos _

#print axioms witt_arc_to_cyclotomic_point433

end LiftingAudit
