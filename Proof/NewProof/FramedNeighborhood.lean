module

public import NewProof.FramedSolutions
public import NewProof.FramedGraph

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A two-sided analytic chart in the actual matrix frame
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries IsLocalRing Matrix LiftingCharZero.PadicFixedDeterminant LiftingAudit
open scoped MvPowerSeries.WithPiTopology Topology

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsNoetherianRing (ultrametricIntegralRing433 K)]
    [Finite (ResidueField (ultrametricIntegralRing433 K))]
    [IsHausdorff (maximalIdeal (ultrametricIntegralRing433 K)) (ultrametricIntegralRing433 K)]
    {p : ℕ} [Fact p.Prime] {k G n B υ : Type} [Field k]
    [UniformSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
    [IsUniformAddGroup (WittVector p k)] [CommRing B] [IsLocalRing B]
    [Algebra (WittVector p k) B] [TopologicalSpace B]
    [Group G] [TopologicalSpace G] [ContinuousInv G] [Fintype n] [DecidableEq n] [Fintype υ]
    {β : G →* GL n k} {T : Finset G} {b d : ℕ}
local notation "O" => ultrametricIntegralRing433 K
local notation "incl" => Subring.subtype (ultrametricIntegralRing433 K)
local notation "W" => WittVector p k
local notation "P" => MvPowerSeries (Coord T n) W

theorem neighborhood (M : EntryChart (B := B) p β T b d)
    (F : Fin b → P) (u : (P ⧸ Ideal.span (Set.range F)) ≃ₐ[W] B)
    (he : ∀ f, u (Ideal.Quotient.mk _ f) = M.chart.evaluate f)
    (e : (Fin b ⊕ υ) ≃ Coord T n) (inc : W →+* O) (hinc : Continuous inc)
    {j : k →+* ResidueField O} (hs : (residue O).comp inc = j.comp WittVector.constantCoeff)
    (hi : IsAdic (maximalIdeal O))
    (a : (Fin b ⊕ υ) → O) (ha : ∀ i, ‖a i‖ < 1)
    (hχ : HasSelectedFormalAnalyticChart433 inc (fun i => renameEquiv W e.symm (F i)) a)
    (φ : B →+* O) (hev : ∀ f, φ (M.chart.evaluate f) = eval₂ inc (a ∘ e.symm) f)
    (hρ : Lifts β j ((Units.map inc.toMonoidHom).comp (teichDet p β))
      (transportRep φ M.chart.universal)) :
    Nonempty (EntryParameters incl β j ((Units.map inc.toMonoidHom).comp (teichDet p β))
      T υ (transportRep φ M.chart.universal)) := by
  let z : (Fin b ⊕ υ) → K := fun i => (a i : K)
  obtain ⟨χ,hpar⟩ := hχ
  have hχ' : Params (equations F e inc) z χ := hpar
  refine graph e (offset M e inc) hρ ?_ hχ' ?_ (lift_solves M F u he e inc hinc hs hi)
  · exact funext fun i => (congrArg incl (eval_entries M.entry inc a e φ hev i)).trans
      (map_add incl _ _)
  · have hz : ‖z‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr ha
    have hn : ∀ᶠ w in 𝓝 z, ‖w‖ < 1 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hz
    filter_upwards [hn] with w hw
    exact lift_of_small M F u he e inc hinc hs hw

#print axioms neighborhood
end NewProof.Framed
