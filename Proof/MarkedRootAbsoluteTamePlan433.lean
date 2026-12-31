module

public import MarkedRootIntegralInertia433
public import MarkedRootTameRelation433
public import MarkedToralSplitGlue433

@[expose] public section


/-! Genuine continuous representations of the original absolute local
Galois group, with prescribed arithmetic Frobenius and a prescribed
generator of its tame inertia. -/
noncomputable section
namespace LiftingAudit.MarkedRoot
open Matrix GroundTheory.LocalField GroundTheory.ProfCoh GroundTheory.LocalField.Abstract ValuativeRel
open scoped GroundTheory.LocalField.Abstract
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [ValuativeExtension F Ω]
local notation "G" => Gal(Ω/F)
local notation "W" => wildInertiaGroup F Ω
local notation "q" => QuotientGroup.mk' W
local notation "T" => G ⧸ W
local notation "deg" => markedToralTameDegree433 (K := F) (Ω := Ω)
variable {O I k : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O] [TotallyDisconnectedSpace O]
  [Fintype I] [DecidableEq I] [Field k]

theorem original_tame_representation (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : (p : 𝓀[F])≠0) (π : O) (hπ : Irreducible π) (e : PrincipalAdicQuotient π 1 ≃+* k)
    (φ τ : G) (hφ : unramifiedDegree F Ω φ=Multiplicative.ofAdd 1) (hτ : τ∈inertiaGroup F Ω)
    (hgen : MarkedToralOriginalTameGenerator433 τ)
    (X Y : GL I O) (hY : GeneralLinearGroup.map (principalAdicMk π 1) Y=1) (hXY : X*Y*X⁻¹=Y^(Nat.card 𝓀[F])) :
    ∃ ρ : G →* GL I O, Continuous ρ ∧ (∀ g : G, g∈W → ρ g=1) ∧ ρ φ=X ∧ ρ τ=Y := by
  let : CompactSpace (Matrix I I O) := inferInstanceAs (CompactSpace (I → I → O))
  let : CompactSpace (GL I O) := inferInstanceAs (CompactSpace (Matrix I I O)ˣ)
  let : TotallyDisconnectedSpace (Matrix I I O) := inferInstanceAs (TotallyDisconnectedSpace (I → I → O))
  let : TotallyDisconnectedSpace (GL I O) := ⟨fun a _ ha => by
    have h := (ha.image _ Units.continuous_val.continuousOn).subsingleton
    exact fun _ hx _ hy => Units.ext (h ⟨_,hx,rfl⟩ ⟨_,hy,rfl⟩)⟩
  obtain ⟨s,t,cs,hs,sφ,tτ,ht⟩ := markedToral_originalTameMarks433 φ τ hφ hτ hgen
  obtain ⟨f,cf,ft⟩ := original_integral_inertia p hp π hπ e t ht Y hY
  obtain ⟨k,ck,kb⟩ := markedToral_unramifiedPowers433 X
  have hb : DenseRange (fun n : ℤ => (Multiplicative.ofAdd (1 : ℤ̂))^n) := markedToral_unramifiedGenerator433.dense
  obtain ⟨R,cR,sR,tR⟩ := MarkedToralSplit.exists_split_hom_on_generators deg s hs markedToral_tameDegreeContinuous433 cs
    (Multiplicative.ofAdd 1) hb t ht f cf k ck (by
      rw [kb,ft,hXY,←ft,←map_pow]
      apply congrArg f
      apply Subtype.ext
      change s (Multiplicative.ofAdd 1)*t.val*(s (Multiplicative.ofAdd 1))⁻¹=t.val^(Nat.card 𝓀[F])
      rw [sφ,tτ]
      exact markedToral_originalFrobeniusRelation433 φ hφ ⟨τ,hτ⟩)
  refine ⟨R.comp q,cR.comp QuotientGroup.continuous_mk,?_,?_,?_⟩
  · intro g hg
    change R (q g)=1
    have h : q g=1 := (QuotientGroup.eq_one_iff g).mpr hg
    exact (congrArg R h).trans R.map_one
  · change R (q φ)=X
    rw [←sφ,sR,kb]
  · change R (q τ)=Y
    rw [←tτ,tR,ft]

theorem original_marks :
    ∃ φ τ : G, unramifiedDegree F Ω φ=Multiplicative.ofAdd 1 ∧ τ∈inertiaGroup F Ω ∧
      MarkedToralOriginalTameGenerator433 τ := by
  obtain ⟨v,hv⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  obtain ⟨_,φ,τ,_,hφ,hi,hg,_,_⟩ := markedToral_existsOriginalRootAndMarks433 (Ω := Ω) (1:ℕ+) 1
    (IsPrimitiveRoot.one_right_iff.mpr rfl) (by simp) v hv
  exact ⟨φ,τ,hφ,hi,hg⟩

#print axioms original_tame_representation
#print axioms original_marks
end LiftingAudit.MarkedRoot
