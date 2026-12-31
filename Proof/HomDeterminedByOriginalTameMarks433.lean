module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import MarkedToralOriginalTameMarks433
public import MarkedToralSplitGlue433

@[expose] public section


noncomputable section
namespace LiftingAudit
open GroundTheory.ProfCoh GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel
open scoped GroundTheory.LocalField.Abstract

variable {F Ω H : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [Group H] [TopologicalSpace H] [T2Space H]
local notation "G" => Gal(Ω/F)
local notation "W" => wildInertiaGroup F Ω
local notation "q" => QuotientGroup.mk' W

/-- Two continuous homomorphisms from the actual absolute group that kill
wild inertia are determined by their values at the same marked generators. -/
theorem homDeterminedByOriginalTameMarks433
    (φ τ : G) (hφ : unramifiedDegree F Ω φ = Multiplicative.ofAdd 1)
    (hτ : τ ∈ inertiaGroup F Ω) (hgen : MarkedToralOriginalTameGenerator433 τ)
    (f g : G →* H) (cf : Continuous f) (cg : Continuous g)
    (kf : ∀ x ∈ W, f x = 1) (kg : ∀ x ∈ W, g x = 1)
    (eqφ : f φ = g φ) (eqτ : f τ = g τ) : f = g := by
  let f₀ := QuotientGroup.lift W f (fun x hx => MonoidHom.mem_ker.mpr (kf x hx))
  let g₀ := QuotientGroup.lift W g (fun x hx => MonoidHom.mem_ker.mpr (kg x hx))
  have cf₀ : Continuous f₀ := (QuotientGroup.isQuotientMap_mk W).continuous_iff.mpr cf
  have cg₀ : Continuous g₀ := (QuotientGroup.isQuotientMap_mk W).continuous_iff.mpr cg
  let d := markedToralTameDegree433 (K := F) (Ω := Ω)
  obtain ⟨s,t,cs,hs,sφ,tτ,ht⟩ := markedToral_originalTameMarks433 φ τ hφ hτ hgen
  have gen := MarkedToralSplit.split_generators d s hs cs
    (Multiplicative.ofAdd 1) markedToral_unramifiedGenerator433.dense t ht
  let E := f₀.eqLocus g₀
  have closed : IsClosed (E : Set (G ⧸ W)) := isClosed_eq cf₀ cg₀
  have incl : ({s (Multiplicative.ofAdd 1),t.val} : Set (G ⧸ W)) ⊆ E := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl
    · rw [sφ]
      exact eqφ
    · rw [tτ]
      exact eqτ
  have top : (⊤ : Subgroup (G ⧸ W)) ≤ E := by
    rw [← gen]
    exact Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr incl) closed
  ext x
  exact top (Subgroup.mem_top (q x))

#print axioms homDeterminedByOriginalTameMarks433
end LiftingAudit
