module

public import NewProof.SelmerCompactLocalTwo

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Exactness at local H² and compact H³
-/
noncomputable section
namespace NewProof.Selmer.Standard.Compact
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option maxRecDepth 7500
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 56000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [∀ v, IsTopologicalGroup (L v)] (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v))
  (T : Action R G) [TopologicalSpace T.M] [DiscreteTopology T.M]
  (ht : Continuous (fun x : G × T.M => T.act x.1 x.2))
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩

local notation "B" => boundary R G T.M V L loc hloc T.act ht
local notation "Z" => CompactZ2 R G T.M V L loc hloc T.act ht
local notation "c" => ConeClass.cl R G T.M V L loc hloc T.act ht
local notation "d₁" => dOne R G T.M T.act ht
local notation "d₂" => dTwo R G T.M T.act ht
local notation "res₁" => restrictOne R G T.M V L loc hloc
local notation "res₂" => restrictTwo R G T.M V L loc hloc
local notation "d₀[" v "]" => dZero R (L v) T.M (localAction R G T.M V L loc T.act v)
  (continuous_localAction R G T.M V L loc hloc T.act ht v)
local notation "d₁[" v "]" => dOne R (L v) T.M (localAction R G T.M V L loc T.act v)
  (continuous_localAction R G T.M V L loc hloc T.act ht v)
local notation "d₂[" v "]" => dTwo R (L v) T.M (localAction R G T.M V L loc T.act v)
  (continuous_localAction R G T.M V L loc hloc T.act ht v)

local notation "D₂" => differentialTwo R G T.M V L loc hloc T.act ht
local notation "K₂" => CompactTwo G T.M V L
local notation "K₃" => CompactThree G T.M V L

local notation "Z₂" => LocalTwo loc hloc T ht
local notation "B₃" => boundary3 loc hloc T ht
local notation "Z₃" => compactZ3 loc hloc T ht
local notation "q₃" => Submodule.mkQ (LinearMap.range (boundary3 loc hloc T ht))
local notation "q₂" => classes₂ loc hloc T ht


def fromLocal : Z₂ →+ compactH3 loc hloc T ht :=
  (q₃).toAddMonoidHom.comp (triples loc hloc T ht)

theorem fromLocal_zero (z : Z₂) :
    fromLocal loc hloc T ht z = 0 ↔ q₂ z ∈ Set.range (loc₂ loc hloc T) := by
  change (Submodule.Quotient.mk (triples loc hloc T ht z) : compactH3 loc hloc T ht) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨⟨x,t⟩,e⟩
    have h : d₂ x = 0 := congrArg (fun k : Z₃ => k.val.1) e
    let u := cycleTwo T ht x h
    refine ⟨cl₂ T u,(local_exact loc hloc T ht u z).mpr fun v => ?_⟩
    exact ⟨t v,congrArg (fun k : Z₃ => k.val.2 v) e⟩
  · rintro ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := T.d1.range.mkQ_surjective x
    choose t ht' using (local_exact loc hloc T ht x z).mp hx
    exact ⟨(two T x,t),Subtype.ext (Prod.ext (two_closed T ht x) (funext ht'))⟩

theorem fromLocal_onto (h : H3Injective loc hloc T ht) :
    Function.Surjective (fromLocal loc hloc T ht) := by
  intro y
  obtain ⟨x,rfl⟩ := (B₃).range.mkQ_surjective y
  obtain ⟨a,ha⟩ := h x.val.1 x.property.1 (fun v => ⟨x.val.2 v,x.property.2 v⟩)
  let k : Z₃ := x - B₃ (a,0)
  have hx : k.val.1 = 0 := by
    change x.val.1 - d₂ a = 0
    exact sub_eq_zero.mpr ha.symm
  have hk (v : V) : d₂[v] (k.val.2 v) = 0 := by
    have t := k.property.2 v
    rwa [hx,map_zero] at t
  let z : Z₂ := fun v => ⟨k.val.2 v,hk v⟩
  have he : fromLocal loc hloc T ht z = q₃ k := by
    apply congrArg q₃
    apply Subtype.ext
    exact Prod.ext hx.symm rfl
  have hb : q₃ (B₃ (a,0)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨(a,0),rfl⟩
  exact ⟨z,by rw [he,show k = x - B₃ (a,0) from rfl,map_sub,hb,sub_zero]⟩

#print axioms fromLocal_zero
#print axioms fromLocal_onto
end NewProof.Selmer.Standard.Compact
