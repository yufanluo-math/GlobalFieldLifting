module

public import NewProof.LocalQuotientChart
public import NewProof.LocalConjugateCurve
public import NewProof.FramedParameters

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The free coordinates give a left inverse to the differential.
The chart also contains the actual small conjugates of each point.
Differentiating those conjugates supplies every integral coboundary. -/
noncomputable section
namespace NewProof.Local
open Matrix Filter Topology IsLocalRing LiftingAudit Framed

variable {G R E ι k c u : Type} [NontriviallyNormedField E] [Fintype c] [Fintype u]
  {F : (u → E) → c → E} {x : u → E}

def select (E : Type) [NontriviallyNormedField E] (pick : u ↪ c) :
    (c → E) →L[E] (u → E) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (pick i)

theorem injective_of_coordinates (pick : u ↪ c) (ha : AnalyticAt E F x)
    (hf : ∀ᶠ y in 𝓝 x, F y ∘ pick = y) : Function.Injective (fderiv E F x) := by
  let L := select E pick
  have h₁ := (L.hasFDerivAt.comp x ha.differentiableAt.hasFDerivAt)
  have h₂ := h₁.congr_of_eventuallyEq (f₁ := id) (hf.mono fun _ hy => hy.symm)
  have he := h₂.unique (hasFDerivAt_id _)
  have hinv : Function.LeftInverse L (fderiv E F x) := fun v => DFunLike.congr_fun he v
  exact hinv.injective

theorem chart_derivative (pick : u ↪ c) (ha : AnalyticAt E F x)
    (hx : F x ∘ pick = x) {z : E → c → E} {v : c → E}
    (hz : HasDerivAt z v 0) (h₀ : z 0 = F x)
    (hinv : ∀ᶠ t in 𝓝 (0 : E), F (z t ∘ pick) = z t) :
    ∃ y, fderiv E F x y = v := by
  let L := select E pick
  have hg := L.hasFDerivAt.comp_hasDerivAt 0 hz
  have he : (L ∘ z) 0 = x := (congrArg L h₀).trans hx
  have hF : HasFDerivAt F (fderiv E F x) ((L ∘ z) 0) := he.symm ▸ ha.differentiableAt.hasFDerivAt
  have hd := hF.comp_hasDerivAt 0 hg
  exact ⟨L v,(hd.congr_of_eventuallyEq (f₁ := z) (hinv.mono fun _ ht => ht.symm)).unique hz⟩

variable [CommRing R] [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] [Field k]
  {β : G →* GL ι k} {j : k →+* ResidueField R} {ψ : G →* Rˣ} {T : Finset G}
  {σ σ₀ : G →* GL ι R} {incl : R →+* E} {π : R}

theorem lifts_conjugate (h : Lifts β j ψ σ) {U : GL ι R}
    (hu : GeneralLinearGroup.map (residue R) U = 1) :
    Lifts β j ψ ((MulAut.conj U).toMonoidHom.comp σ) := by
  refine ⟨(continuous_const.mul h.1).mul continuous_const,?_,?_⟩
  · apply MonoidHom.ext
    intro g
    change GeneralLinearGroup.det (U * σ g * U⁻¹) = ψ g
    rw [map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det U), mul_assoc,
      mul_inv_cancel, mul_one]
    exact DFunLike.congr_fun h.2.1 g
  · apply MonoidHom.ext
    intro g
    change GeneralLinearGroup.map (residue R) (U * σ g * U⁻¹) = _
    rw [map_mul, map_mul, map_inv (GeneralLinearGroup.map _), hu, one_mul, inv_one, mul_one]
    exact DFunLike.congr_fun h.2.2 g

variable [CompleteSpace E]

theorem framed_conjugations (P : EntryParameters incl β j ψ T u σ₀)
    (h : IntegralBall incl π) (hπ : principalAdicIdeal π = maximalIdeal R)
    (ha : AnalyticAt E P.χ x) (hx : P.χ x ∘ P.pick = x)
    (hinv : ∀ᶠ z in 𝓝 (P.χ x),
      (∃ ρ, Lifts β j ψ ρ ∧ entries incl T ρ = z) → P.χ (z ∘ P.pick) = z)
    (hs : Lifts β j ψ σ) (he : entries incl T σ = P.χ x) :
    Conjugations incl (σ ∘ (Subtype.val : T → G)) (fderiv E P.χ x) := by
  intro B
  let A : T → GL ι R := fun i => σ i.val
  let z := conjugateEntries incl A B
  have hz := conjugateEntries_deriv incl A B
  have h₀ : z 0 = P.χ x := (conjugateEntries_zero incl A B).trans he
  apply chart_derivative P.pick ha hx hz h₀
  have ht : Tendsto z (𝓝 0) (𝓝 (P.χ x)) := h₀ ▸ hz.continuousAt.tendsto
  filter_upwards [ht.eventually hinv, h.small_conjugator hπ B] with t hy hU
  obtain ⟨U,hu,hv⟩ := hU
  exact hy ⟨_,lifts_conjugate hs hu,(conjugateEntries_eq A hv).symm⟩

theorem framed_nearby (P : EntryParameters incl β j ψ T u σ₀)
    (h : IntegralBall incl π) (hπ : principalAdicIdeal π = maximalIdeal R) :
    ∀ᶠ x in 𝓝 (entries incl T σ₀ ∘ P.pick), ∀ σ, Lifts β j ψ σ → entries incl T σ = P.χ x →
      ParamAt incl (Subtype.val : T → G) σ₀ P.χ (fderiv E P.χ) x σ := by
  have hi := P.inverse
  rw [← P.center] at hi
  filter_upwards [P.analytic.eventually_analyticAt, P.forward,
    P.analytic.continuousAt.tendsto.eventually hi.eventually_nhds] with x ha hf hi
  intro σ hs he
  exact ⟨hs.1, fun g => DFunLike.congr_fun (hs.2.1.trans P.lift.2.1.symm) g, he.symm,
    framed_conjugations P h hπ ha hf.1 hi hs he⟩

end NewProof.Local
