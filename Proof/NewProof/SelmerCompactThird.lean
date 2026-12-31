module

public import NewProof.SelmerCompactReps

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Continuous compact cohomology in degree three

In degree three we write the local component of a cone cochain
with the opposite sign. Thus the boundary of (a,b) has local part
res a + d b and a cycle (z,t) satisfies d t = res z.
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


def closed3 (x : C3 G T.M) : Prop :=
  ∀ a b g h, T.act a (x (b,g,h)) - x (a*b,g,h) + x (a,b*g,h) - x (a,b,g*h) + x (a,b,g) = 0

lemma closed3_d₂ (x : C2 G T.M) : closed3 T (d₂ x) := by
  intro a b g h
  simp only [dTwo,LinearMap.coe_mk,AddHom.coe_mk,ContinuousMap.coe_mk,
    map_mul,LinearEquiv.mul_apply,map_sub,map_add,mul_assoc]
  abel

def resThree (v : V) : C3 G T.M →ₗ[R] C3 (L v) T.M where
  toFun z := ⟨fun x => z (loc v x.1,loc v x.2.1,loc v x.2.2),
    z.continuous.comp ((hloc v).prodMap ((hloc v).prodMap (hloc v)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma resThree_d₂ (v : V) (x : C2 G T.M) :
    resThree loc hloc T v (d₂ x) = d₂[v] (res₂ v x) := by
  ext ⟨a,b,g⟩
  change T.act (loc v a) (x (loc v b,loc v g)) - x (loc v a * loc v b, loc v g) +
    x (loc v a,loc v b * loc v g) - x (loc v a,loc v b) =
    T.act (loc v a) (x (loc v b,loc v g)) - x (loc v (a*b),loc v g) +
    x (loc v a,loc v (b*g)) - x (loc v a,loc v b)
  rw [map_mul,map_mul]

def compactZ3 : Submodule R (K₃) where
  carrier := {x | closed3 T x.1 ∧ ∀ v, d₂[v] (x.2 v) = resThree loc hloc T v x.1}
  zero_mem' := ⟨fun _ _ _ _ => by simp,fun _ => (map_zero _).trans (map_zero _).symm⟩
  add_mem' := by
    intro x y hx hy
    constructor
    · intro a b g h
      simp only [Prod.fst_add,ContinuousMap.add_apply,map_add]
      rw [← hx.1 a b g h]
      have e := hy.1 a b g h
      conv_rhs => rw [← add_zero (_ + _),← e]
      abel
    · intro v
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,hx.2,hy.2]
  smul_mem' := by
    intro r x hx
    constructor
    · intro a b g h
      simp only [Prod.smul_fst,ContinuousMap.smul_apply,map_smul,← smul_sub,← smul_add]
      rw [hx.1 a b g h,smul_zero]
    · intro v
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,hx.2]

def boundary3 : K₂ →ₗ[R] compactZ3 loc hloc T ht :=
  (D₂).codRestrict _ (by
    intro x
    refine ⟨closed3_d₂ T ht x.1,?_⟩
    intro v
    change d₂[v] (res₂ v x.1 + d₁[v] (x.2 v)) = resThree loc hloc T v (d₂ x.1)
    have e : d₂[v] (d₁[v] (x.2 v)) = 0 :=
      LinearMap.congr_fun (dTwo_comp_dOne R (L v) T.M _ _) (x.2 v)
    rw [map_add,e,add_zero,resThree_d₂])

abbrev compactH3 := compactZ3 loc hloc T ht ⧸ (boundary3 loc hloc T ht).range

/-- Injectivity of global H³ to the local product, expressed on
representatives with the actual local differentials. -/
def H3Injective : Prop :=
  ∀ z : C3 G T.M, closed3 T z →
    (∀ v, ∃ x : C2 (L v) T.M, d₂[v] x = resThree loc hloc T v z) →
    ∃ x : C2 G T.M, d₂ x = z

#print axioms compactH3
#print axioms H3Injective
end NewProof.Selmer.Standard.Compact
