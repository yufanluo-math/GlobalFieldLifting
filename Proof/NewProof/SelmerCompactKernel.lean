module

public import NewProof.SelmerCompactConnecting

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The kernel of projection from compact H²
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

local notation "D₁" => compactδ loc hloc T ht
local notation "Z₁" => LocalOne loc hloc T ht


theorem project_kernel (y : compactH2 loc hloc T ht) :
    project loc hloc T ht y = 0 ↔ y ∈ Set.range (D₁) := by
  constructor
  · obtain ⟨x,rfl⟩ := (B).range.mkQ_surjective y
    intro h
    obtain ⟨f,hf⟩ := (cl₂_zero T ht (globalTwo loc hloc T ht x)).mp h
    let k : Z := x - B (f,0)
    have hx : k.val.1 = 0 := by
      change x.val.1 - d₁ f = 0
      exact sub_eq_zero.mpr hf.symm
    have hk (v : V) : d₁[v] (k.val.2 v) = 0 := by
      have t := localTwo loc hloc T ht k v
      rwa [hx,map_zero,zero_add] at t
    let z : Z₁ := fun v => ⟨k.val.2 v,hk v⟩
    have he : D₁ z = c k := by
      apply congrArg c
      apply Subtype.ext
      exact Prod.ext hx.symm rfl
    refine ⟨z,?_⟩
    rw [he,show k = x - B (f,0) from rfl,map_sub,ConeClass.cl_bdy,sub_zero]
  · rintro ⟨z,rfl⟩
    exact map_zero (cl₂ T)

#print axioms project_kernel
end NewProof.Selmer.Standard.Compact
