module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.FramedChart
public import NewProof.FramedLocalStructure
public import OriginalLocalFramedArtinGenerators433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# From an arbitrary local representation to the framed chart

The finite tuple retains the dense-generation assertion on the original
Galois group. Its common kernel is defined without reference to lifts.
The residue argument follows originalVAdicWittFramedArtinCore433.
-/
noncomputable section
namespace NewProof.Framed
open Matrix IsLocalRing LiftingAudit LiftingCharZero.PadicFixedDeterminant
open scoped Padic MvPowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime] {F k n G : Type} [Field F] [CharZero F] [Algebra ℚ_[p] F]
    [Module.Finite ℚ_[p] F] [Field k] [Finite k] [CharP k p]
    [Fintype n] [DecidableEq n] [Nonempty n] [Group G] [TopologicalSpace G]

def commonKernel (p : ℕ) (β : G →* GL n k) : Subgroup G :=
  (originalKernelOfTheMaximalLocalProPQuotient433 β.ker p).map β.ker.subtype

def Generates (p : ℕ) (β : G →* GL n k) (T : Finset G) [IsTopologicalGroup G] : Prop :=
  (Subgroup.closure ((T : Set G) ∪ (commonKernel p β : Set G))).topologicalClosure = ⊤

local notation "W" => WittVector p k
local notation "rW" => (WittVector.constantCoeff : W →+* k)

variable [UniformSpace (WittVector p k)] [IsTopologicalRing (WittVector p k)]
    [IsUniformAddGroup (WittVector p k)]
    {β : LocalGalois F →* GL n k}

theorem original_chart (splitting : FiniteSplitting) (mats : Matsumura212) (bip : BIP)
    (hW : IsAdic (Ideal.span ({(p : W)} : Set W))) (cβ : IsLocallyConstant β) :
    ∃ (T : Finset (LocalGalois F)) (_ : Generates p β T)
      (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : Algebra W B)
      (_ : TopologicalSpace B) (_ : IsTopologicalRing B) (c : ℕ),
      Nonempty (EntryChart (B := B) p β T c (Module.finrank ℚ_[p] F)) := by
  obtain ⟨val,top,loc⟩ := local_structure p F
  have hn : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨T,hT,hK⟩ := originalLocalFramedArtin_generators433 F (AlgebraicClosure F) p hn rW β cβ
  let : CompactSpace W := witt_compactSpace_primeAdic433 p k hW
  let : T2Space W := (hW.isAdicComplete_iff.mp inferInstance).2
  have hs := WittVector.constantCoeff_surjective p (R := k)
  have hm : maximalIdeal W = Ideal.span ({(p : W)} : Set W) :=
    (ker_eq_maximalIdeal rW hs).symm.trans WittVector.ker_constantCoeff
  have ha : IsAdic (maximalIdeal W) := hm.symm ▸ hW
  let : TopologicalSpace k := ⊥
  let : DiscreteTopology k := ⟨rfl⟩
  have hc : IsLocallyConstant rW := (IsLocallyConstant.iff_continuous _).mpr
    (continuous_adic_to_Artin_of_ideal_map433 rW ha (map_maximalIdeal_of_surjective rW hs).le)
  obtain ⟨B,bRing,bLoc,bAlg,bTop,bTopoRing,⟨M⟩⟩ :=
    literal_presentation rW hs hc β cβ (teichDet p β) (teichDet_reduction p β) T _ hT hK
  obtain ⟨c,hc'⟩ := chart_of_presentation splitting mats bip hW cβ M
  exact ⟨T,hT,B,bRing,bLoc,bAlg,bTop,bTopoRing,c,hc'⟩

#print axioms original_chart
end NewProof.Framed
