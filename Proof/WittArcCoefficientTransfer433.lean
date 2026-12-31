module

public import WittFormalArcBaseChange433
public import WittFiniteSpectralArc433
public import EvalFormalVariableReindex433

@[expose] public section


noncomputable section

open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology Topology

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries LiftingCharZero.FormalArc

/-- Change the source coefficient map in convergent evaluation of an
actual formal series. The evaluation is taken at the same point. -/
theorem eval₂_map_source433 {R S T σ : Type*}
    [CommRing R] [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]
    [CommRing S] [UniformSpace S] [IsTopologicalRing S] [IsUniformAddGroup S]
    [CommRing T] [UniformSpace T] [IsTopologicalRing T] [IsUniformAddGroup T]
    [T2Space T] [CompleteSpace T] [IsLinearTopology T T]
    (j : R →+* S) (c : S →+* T) (hj : Continuous j) (hc : Continuous c)
    (a : σ → T) (ha : HasEval a) (F : MvPowerSeries σ R) :
    eval₂ c a (MvPowerSeries.map j F) = eval₂ (c.comp j) a F := by
  have h1 := hasSum_eval₂ hc ha (MvPowerSeries.map j F)
  have h2 := hasSum_eval₂ (φ := c.comp j) (hc.comp hj) ha F
  simp only [RingHom.comp_apply, coeff_map] at h1 h2
  exact h1.unique h2

/-- The actual map of Witt vectors is continuous for the two prime-adic topologies. -/
theorem continuous_wittMap_of_isAdic433 {p : ℕ} [Fact p.Prime] {k l : Type*}
    [Field k] [Field l]
    [TopologicalSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
    [TopologicalSpace (WittVector p l)] [IsTopologicalRing (WittVector p l)]
    (j : k →+* l)
    (hk : IsAdic (Ideal.span ({(p : WittVector p k)} : Set (WittVector p k))))
    (hl : IsAdic (Ideal.span ({(p : WittVector p l)} : Set (WittVector p l)))) :
    Continuous (WittVector.map (p := p) j) := by
  let a : WittVector p k →+* WittVector p l := WittVector.map j
  let I := Ideal.span ({(p : WittVector p k)} : Set (WittVector p k))
  let J := Ideal.span ({(p : WittVector p l)} : Set (WittVector p l))
  have hIJ : I.map a = J := by
    simp only [I, J, Ideal.map_span, Set.image_singleton, map_natCast]
  apply continuous_of_continuousAt_zero a.toAddMonoidHom
  change Filter.Tendsto a (𝓝 0) (𝓝 (a 0))
  rw [map_zero, hk.hasBasis_nhds_zero.tendsto_iff hl.hasBasis_nhds_zero]
  refine fun n _ => ⟨n, trivial, fun z hz => ?_⟩
  change a z ∈ J ^ n
  rw [← hIJ, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem a hz

/-- The Hensel determinant is the selected formal Jacobian minor already
used in the special-fibre argument. It commutes with coefficient maps. -/
theorem map_formalSelectedJacobianDet433 {R S σ τ : Type*} [CommRing R] [CommRing S]
    [Fintype σ] [DecidableEq σ] (c : R →+* S) (F : σ → MvPowerSeries (σ ⊕ τ) R) :
    MvPowerSeries.map c (formalSelectedJacobianDet F) =
      formalSelectedJacobianDet (fun j => MvPowerSeries.map c (F j)) :=
  map_selectedJacobianMinor c Sum.inl F

/-- The arc obtained from the actual special fibre remains a solution and
detects the same formal determinant after changing the Witt coefficients. -/
theorem witt_arc_hensel_conditions433 {p : ℕ} [Fact p.Prime] {k l σ τ : Type*}
    [Field k] [Field l] [Fintype σ] [DecidableEq σ] [Finite τ]
    (j : k →+* l) (a : (σ ⊕ τ) → PowerSeries l)
    (ha : ∀ i, PowerSeries.constantCoeff (a i) = 0)
    (F : σ → MvPowerSeries (σ ⊕ τ) (WittVector p k))
    (hsolves : ∀ i, evalAlongArc j a (MvPowerSeries.map
      (WittVector.constantCoeff : WittVector p k →+* k) (F i)) = 0)
    (hdet : evalAlongArc j a (MvPowerSeries.map
      (WittVector.constantCoeff : WittVector p k →+* k) (formalSelectedJacobianDet F)) ≠ 0) :
    (∀ i, evalAlongArc (RingHom.id l) a (MvPowerSeries.map
      (WittVector.constantCoeff : WittVector p l →+* l)
      (MvPowerSeries.map (WittVector.map j) (F i))) = 0) ∧
    evalAlongArc (RingHom.id l) a (MvPowerSeries.map
      (WittVector.constantCoeff : WittVector p l →+* l)
      (formalSelectedJacobianDet (fun i => MvPowerSeries.map (WittVector.map j) (F i)))) ≠ 0 := by
  constructor
  · intro i
    rw [evalAlongArc_witt_coefficient_extension433 j a ha (F i)]
    exact hsolves i
  · rw [← map_formalSelectedJacobianDet433, evalAlongArc_witt_coefficient_extension433 j a ha]
    exact hdet

#print axioms eval₂_map_source433
#print axioms continuous_wittMap_of_isAdic433
#print axioms map_formalSelectedJacobianDet433
#print axioms witt_arc_hensel_conditions433

end LiftingCharZero.PadicFixedDeterminant
