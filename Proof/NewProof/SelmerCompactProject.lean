module

public import NewProof.SelmerCompactReps

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Projection from compact to ordinary cohomology

Projecting a cone cycle yields an ordinary two-cocycle, well defined
in the quotient. Its image is exactly the kernel of localization.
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


def globalTwo (x : Z) : T.Z2 :=
  cycleTwo T ht x.val.1 (congrArg Prod.fst (LinearMap.mem_ker.mp x.property))

def projectZ : Z →ₗ[R] T.Z2 where
  toFun := globalTwo loc hloc T ht
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def project : compactH2 loc hloc T ht →ₗ[R] T.H2 :=
  (B).range.mapQ T.d1.range (projectZ loc hloc T ht) (by
    rintro _ ⟨⟨f,t⟩,rfl⟩
    exact ⟨⟨f,(IsLocallyConstant.iff_continuous _).mpr f.continuous⟩,rfl⟩)

lemma project_apply (x : Z) :
    project loc hloc T ht (c x) = cl₂ T (globalTwo loc hloc T ht x) := rfl

lemma localTwo (x : Z) (v : V) : res₂ v x.val.1 + d₁[v] (x.val.2 v) = 0 :=
  congrFun (congrArg Prod.snd (LinearMap.mem_ker.mp x.property)) v

theorem restrict_zero (x : T.Z2) :
    loc₂ loc hloc T (cl₂ T x) = 0 ↔
      ∀ v, ∃ f : C1 (L v) T.M, d₁[v] f = res₂ v (two T x) := by
  rw [funext_iff]
  apply forall_congr'
  intro v
  have hres : d₂[v] (res₂ v (two T x)) = 0 := by
    ext ⟨a,b,k⟩
    change T.act (loc v a) (x.val (loc v b) (loc v k)) - x.val (loc v (a*b)) (loc v k) +
      x.val (loc v a) (loc v (b*k)) - x.val (loc v a) (loc v b) = 0
    rw [map_mul,map_mul]
    exact DFunLike.congr_fun (two_closed T ht x) (loc v a,loc v b,loc v k)
  exact @cl₂_zero R (L v) _ _ _ _ (atLocal loc hloc T v)
    (inferInstanceAs (TopologicalSpace T.M)) (inferInstanceAs (DiscreteTopology T.M))
    (continuous_localAction R G T.M V L loc hloc T.act ht v)
    (@cycleTwo R (L v) _ _ _ _ (atLocal loc hloc T v)
      (inferInstanceAs (TopologicalSpace T.M)) (inferInstanceAs (DiscreteTopology T.M))
      (continuous_localAction R G T.M V L loc hloc T.act ht v) (res₂ v (two T x)) hres)

theorem project_exact :
    Function.Exact (project loc hloc T ht) (loc₂ loc hloc T) := by
  intro y
  constructor
  · obtain ⟨x,rfl⟩ := T.d1.range.mkQ_surjective y
    intro h
    choose f hf using (restrict_zero loc hloc T ht x).mp h
    let z : Z := ⟨(two T x,fun v => -f v),by
      apply Prod.ext
      · exact two_closed T ht x
      · funext v
        change res₂ v (two T x) + d₁[v] (-f v) = 0
        rw [map_neg,hf,add_neg_cancel]⟩
    exact ⟨c z,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := (B).range.mkQ_surjective y
    apply (restrict_zero loc hloc T ht (globalTwo loc hloc T ht x)).mpr
    intro v
    refine ⟨-x.val.2 v,?_⟩
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left (localTwo loc hloc T ht x v)).symm

#print axioms project_exact
end NewProof.Selmer.Standard.Compact
