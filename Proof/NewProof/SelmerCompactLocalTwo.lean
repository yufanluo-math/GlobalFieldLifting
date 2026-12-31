module

public import NewProof.SelmerCompactThird

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Local two-cocycles and compact three-cocycles

All maps between these quotients come from actual restrictions
and representatives on the chosen family of local groups.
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


abbrev localZ2 (v : V) := Z2 R (L v) T.M (localAction R G T.M V L loc T.act v)
  (continuous_localAction R G T.M V L loc hloc T.act ht v)
abbrev LocalTwo := ∀ v, localZ2 loc hloc T ht v

local notation "Z₂" => LocalTwo loc hloc T ht

def asLocalTwo (v : V) (x : localZ2 loc hloc T ht v) : (atLocal loc hloc T v).Z2 :=
  @cycleTwo R (L v) _ _ _ _ (atLocal loc hloc T v)
    (inferInstanceAs (TopologicalSpace T.M)) (inferInstanceAs (DiscreteTopology T.M))
    (continuous_localAction R G T.M V L loc hloc T.act ht v) x.val x.property

def classes₂ : Z₂ →+ Tuple₂ loc hloc T :=
  AddMonoidHom.mk' (fun z v => cl₂ (atLocal loc hloc T v) (asLocalTwo loc hloc T ht v (z v)))
    (fun _ _ => rfl)

theorem classes₂_onto : Function.Surjective (classes₂ loc hloc T ht) := by
  intro x
  choose z hz using fun v => (atLocal loc hloc T v).d1.range.mkQ_surjective (x v)
  let t : Z₂ := fun v => ⟨@two R (L v) _ _ _ (atLocal loc hloc T v)
    (inferInstanceAs (TopologicalSpace T.M)) (z v),
    @two_closed R (L v) _ _ _ _ (atLocal loc hloc T v)
      (inferInstanceAs (TopologicalSpace T.M)) (inferInstanceAs (DiscreteTopology T.M))
      (continuous_localAction R G T.M V L loc hloc T.act ht v) (z v)⟩
  exact ⟨t,funext hz⟩

def restrictZ2 (x : T.Z2) (v : V) : (atLocal loc hloc T v).Z2 :=
  ⟨fun a b => x.val (loc v a) (loc v b),
    x.property.1.comp_continuous ((hloc v).prodMap (hloc v)),by
      intro a b d
      dsimp only
      rw [map_mul,map_mul]
      exact x.property.2 _ _ _⟩

theorem local_exact (x : T.Z2) (z : Z₂) :
    loc₂ loc hloc T (cl₂ T x) = classes₂ loc hloc T ht z ↔
    ∀ v, ∃ f : C1 (L v) T.M, res₂ v (two T x) + d₁[v] f = (z v).val := by
  rw [funext_iff]
  apply forall_congr'
  intro v
  let a := atLocal loc hloc T v
  change cl₂ a (restrictZ2 loc hloc T x v) = cl₂ a (asLocalTwo loc hloc T ht v (z v)) ↔ _
  rw [eq_comm,← sub_eq_zero,← map_sub]
  rw [@cl₂_zero R (L v) _ _ _ _ (atLocal loc hloc T v)
    (inferInstanceAs (TopologicalSpace T.M)) (inferInstanceAs (DiscreteTopology T.M))
    (continuous_localAction R G T.M V L loc hloc T.act ht v)]
  apply exists_congr
  intro b
  change d₁[v] b = (z v).val - res₂ v (two T x) ↔ _
  rw [eq_sub_iff_add_eq,add_comm]

def triples : Z₂ →+ compactZ3 loc hloc T ht := AddMonoidHom.mk'
  (fun z => ⟨(0,fun v => (z v).val),fun _ _ _ _ => by simp,fun v => by
    rw [map_zero]
    exact (z v).property⟩)
  (fun _ _ => Subtype.ext (Prod.ext (zero_add _).symm rfl))

#print axioms local_exact
#print axioms triples
end NewProof.Selmer.Standard.Compact
