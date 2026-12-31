module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.FramedEntries
public import NewProof.FramedComplete
public import FramedArtinCoreOfDeterminantQuotient433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A framed determinant quotient with its literal matrix variables

The quotient argument follows OriginalFramedArtinCoreFromFiniteGenerators433.
The presentation retains the chosen matrix entries and the composite
quotient map, also at the residue level.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries Matrix IsLocalRing LiftingCharZero.PadicFixedDeterminant
open scoped MvPowerSeries.WithPiTopology

universe u
variable {W k G n B : Type u} [CommRing W] [Field k] [Group G]
    [Fintype n] [DecidableEq n] [TopologicalSpace G] [CommRing B]
    [Algebra W B] [IsLocalRing B] [TopologicalSpace B]

structure EntryPresentation [TopologicalSpace W] (r : W →+* k)
    (ψ : G →* Wˣ) (β : G →* GL n k) (T : Finset G) where
  core : FramedArtinCore433 (R := B) r ψ β
  evaluate : MvPowerSeries (Coord T n) W →ₐ[W] B
  quotient : Topology.IsQuotientMap evaluate
  residual : core.residue.comp evaluate.toRingHom = r.comp constantCoeff
  lifts : Coord T n → W
  red_lifts : ∀ j, r (lifts j) = matEntry β j
  entry : ∀ j : Coord T n, matEntry core.universal.val j = evaluate (affineEntry lifts j)

variable [UniformSpace W] [IsUniformAddGroup W] [IsTopologicalRing W] [IsLocalRing W]
    [IsNoetherianRing W] [CompactSpace W] [T2Space W] [Finite k] [IsTopologicalGroup G]

theorem literal_presentation (r : W →+* k) (rs : Function.Surjective r) (cr : IsLocallyConstant r)
    (β : G →* GL n k) (cβ : IsLocallyConstant β)
    (ψ : G →* Wˣ) (hψ : GeneralLinearGroup.det.comp β = (Units.map r).comp ψ)
    (T : Finset G) (K : Subgroup G)
    (dense : (Subgroup.closure ((T : Set G) ∪ (K : Set G))).topologicalClosure = ⊤)
    (trivial : ∀ (A : FramedArtinTarget433 r) (ρ : FramedArtinLift433 A β),
      ∀ g ∈ K, ρ.val g = 1) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra W B)
      (_ : TopologicalSpace B) (_ : IsTopologicalRing B),
      Nonempty (EntryPresentation (B := B) r ψ β T) := by
  let σ := Coord T n
  let P := MvPowerSeries σ W
  let rP : P →+* k := r.comp constantCoeff
  let : CompactSpace P := inferInstanceAs (CompactSpace ((σ →₀ ℕ) → W))
  choose c hc using fun j : Coord T n => rs (matEntry β j)
  obtain ⟨M,hM,ev⟩ := affine_matrices hc (ker_eq_maximalIdeal r rs) cr
    (compactNoetherianLocal_isAdic433 W)
  obtain ⟨I,rQ,U,hres,cU,rU,hU,rep⟩ :=
    compactDiagonalQuotient_representsFramedArtin433 r rP β cβ T K dense trivial M ev
  let Q := P ⧸ I
  obtain ⟨hQ,hno,hcom,had⟩ := completeQuotient rQ
  let : IsLocalRing Q := hQ
  let : IsNoetherianRing Q := hno
  let : IsAdicComplete (maximalIdeal Q) Q := hcom
  have hr : rQ.comp (algebraMap W Q) = r :=
    RingHom.ext fun x => (DFunLike.congr_fun hres (C x)).trans (congrArg r (constantCoeff_C x))
  have sur : Function.Surjective rQ := by
    intro x
    obtain ⟨y,hy⟩ := rs x
    exact ⟨algebraMap W Q y,(DFunLike.congr_fun hr y).trans hy⟩
  let J := determinantRelationIdeal U ((Units.map (algebraMap W Q).toMonoidHom).comp ψ)
  obtain ⟨hB,core,rB,uB⟩ := framedArtinCore_of_determinantQuotient433
    had r rQ (ker_eq_maximalIdeal rQ sur) sur hr β ψ hψ U cU rU (by
      intro A _ _ _ _ _ _ rA hk hs ha ρ cρ rρ
      let A' : FramedArtinTarget433 r := {
        carrier := A
        residue := rA
        ker_residue := hk
        surj_residue := hs
        scalar_residue := ha
      }
      exact rep A' ⟨ρ,cρ,rρ⟩)
  let e := (Ideal.Quotient.mkₐ W J).comp (Ideal.Quotient.mkₐ W I)
  refine ⟨Q ⧸ J,inferInstance,hB,inferInstance,inferInstance,inferInstance,
    ⟨⟨core,e,?_,?_,c,hc,?_⟩⟩⟩
  · exact (QuotientRing.isOpenQuotientMap_mk J).isQuotientMap.comp
      (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap
  · exact RingHom.ext fun f => (DFunLike.congr_fun rB (Ideal.Quotient.mk I f)).trans
      (DFunLike.congr_fun hres f)
  · intro j
    rw [uB]
    unfold matEntry
    rw [MonoidHom.comp_apply,hU]
    exact congrArg e (hM j)

#print axioms literal_presentation
end NewProof.Framed
