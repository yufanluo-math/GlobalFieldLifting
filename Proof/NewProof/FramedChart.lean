module

public import NewProof.FramedEquations
public import NewProof.FramedArc

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A framed chart with specified matrix coordinates
-/
noncomputable section
namespace NewProof.Framed
open Matrix IsLocalRing LiftingCharZero.PadicFixedDeterminant
open scoped Padic MvPowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime] {F k n B : Type} [Field F] [CharZero F] [Algebra ℚ_[p] F]
    [Module.Finite ℚ_[p] F] [Field k] [Finite k] [CharP k p]
    [Fintype n] [DecidableEq n] [Nonempty n]
    [TopologicalSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
    [CommRing B] [IsLocalRing B] [TopologicalSpace B] [Algebra (WittVector p k) B]

local notation "W" => WittVector p k
local notation "rW" => (WittVector.constantCoeff : W →+* k)

structure EntryChart (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    [TopologicalSpace (WittVector p k)] {B : Type} [CommRing B] [IsLocalRing B]
    [TopologicalSpace B] [Algebra (WittVector p k) B]
    {G : Type} [Group G] [TopologicalSpace G]
    (β : G →* GL n k) (T : Finset G) (b d : ℕ) where
  chart : FramedChart (B := B) (σ := Coord T n) WittVector.constantCoeff (p : WittVector p k)
    β (teichDet p β) b d
  lifts : Coord T n → WittVector p k
  red_lifts : ∀ j, WittVector.constantCoeff (lifts j) = matEntry β j
  entry : ∀ j : Coord T n, matEntry chart.universal j = chart.evaluate (affineEntry lifts j)

variable {T : Finset (LocalGalois F)} {β : LocalGalois F →* GL n k}

theorem chart_of_presentation (splitting : FiniteSplitting) (mats : Matsumura212) (bip : BIP)
    (hW : IsAdic (Ideal.span ({(p : W)} : Set W))) (cβ : IsLocallyConstant β)
    (M : EntryPresentation (B := B) rW (teichDet p β) β T) :
    ∃ b, Nonempty (EntryChart (B := B) p β T b (Module.finrank ℚ_[p] F)) := by
  obtain ⟨e⟩ := choose_enlargement splitting hW β
  obtain ⟨b,P,hP,hprime,hreg,hd⟩ := enlarged_equations mats bip cβ M e
  obtain ⟨f,hf,_,harc⟩ := descend_arc rW (residue e.S) e.res (RingHom.ker M.evaluate)
    P hP hprime hreg
  have dim : Fintype.card (Coord T n) - b =
      (Fintype.card n ^ 2 - 1) * (Module.finrank ℚ_[p] F + 1) := by
    rw [hd,Nat.add_sub_cancel]
  let N : FramedChart (B := B) (σ := Coord T n) rW (p : W) β (teichDet p β) b
      (Module.finrank ℚ_[p] F) := {
    core := M.core
    uniformizer := WittVector.ker_constantCoeff
    evaluate := M.evaluate
    evaluateQuotient := M.quotient
    residueOfEvaluation := M.residual
    equations := f
    relationIdeal := hf
    arc := harc
    dimension := dim
  }
  exact ⟨b,⟨⟨N,M.lifts,M.red_lifts,M.entry⟩⟩⟩

#print axioms chart_of_presentation
end NewProof.Framed
