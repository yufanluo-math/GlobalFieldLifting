module

public import MarkedToralIntegralFrobenius433
public import StandardTamePresentation
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section


/-! Realization on the original marked tame quotient. The entire integral
local determinant and all continuous quotients killing the new factor are
preserved. -/
noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option maxHeartbeats 1400000
variable {G O I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing O] [TopologicalSpace O] [IsTopologicalRing O] [T2Space O] [CompactSpace O]
  [TotallyDisconnectedSpace O] [Fintype I] [DecidableEq I]

omit [IsTopologicalRing O] [T2Space O] [CompactSpace O] in
private theorem markedToral_targetDisconnected433 : TotallyDisconnectedSpace (GL I O) := by
  let : TotallyDisconnectedSpace (Matrix I I O) := inferInstanceAs (TotallyDisconnectedSpace (I → I → O))
  exact ⟨fun s _ hs => by
    have h := hs.image _ Units.continuous_val.continuousOn
    have ht := h.subsingleton
    intro a ha b hb
    apply Units.ext
    exact ht ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩⟩

theorem markedToral_modifiedLocalPlan433 {Q : ℕ} (tame : StandardTamePresentation.Presentation.{0,0} G Q)
    (P : G →* GL I O) (hP : Continuous P) (y : I → Oˣ) (hY : P tame.tau = RegularFrobenius.diagonalUnit y)
    (i j : I) (s : Oˣ) :
    let Z := markedToralPair433 i j s
    ∃ P' : G →* GL I O, Continuous P' ∧ P' tame.phi = Z * P tame.phi ∧
      P' tame.tau = P tame.tau ∧ (∀ g, (P' g).val.det = (P g).val.det) ∧
      (∀ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
        (f : GL I O →* H), Continuous f → f Z = 1 → f.comp P' = f.comp P) := by
  let : CompactSpace (Matrix I I O) := inferInstanceAs (CompactSpace (I → I → O))
  let : CompactSpace (GL I O) := inferInstanceAs (CompactSpace (Matrix I I O)ˣ)
  let : TotallyDisconnectedSpace (GL I O) := markedToral_targetDisconnected433
  let Z := markedToralPair433 i j s
  let Y := RegularFrobenius.diagonalUnit y
  have hrel : P tame.phi*Y*(P tame.phi)⁻¹=Y^Q := by
    simpa only [map_mul, map_inv, map_pow, hY, Y] using congrArg P tame.tame_relation
  have hz := markedToral_modifyFrobenius433 i j s y (P tame.phi) Q hrel
  obtain ⟨P',hP',hφ',hτ'⟩ := tame.universal (GL I O) (Z*P tame.phi) Y hz.2
  have hτ : P' tame.tau = P tame.tau := hτ'.trans hY.symm
  have preserved {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      (f : GL I O →* H) (cf : Continuous f) (hf : f Z = 1) : f.comp P' = f.comp P := by
    apply tame.hom_unique H _ _ (cf.comp hP') (cf.comp hP)
    · change f (P' tame.phi) = f (P tame.phi)
      rw [hφ', map_mul, hf, one_mul]
    · exact congrArg f hτ
  have hd := preserved GeneralLinearGroup.det GeneralLinearGroup.continuous_det
    (Units.ext (markedToralPair_det433 i j s))
  exact ⟨P',hP',hφ',hτ,fun g => congrArg Units.val (DFunLike.congr_fun hd g),preserved⟩

#print axioms markedToral_modifiedLocalPlan433
end LiftingAudit
