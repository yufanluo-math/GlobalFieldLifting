module

public import Unconditional.GlobalCoChange

@[expose] public section


/-!
# The compact coefficient connecting map

For a short exact sequence A → B → D, lift a degree-two cycle for D.
The differential of the lift takes values in A. Its compact class is
independent of the lift and the original representative.
-/
noncomputable section
namespace GlobalProof.FF.GlobalLong.Cone
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [∀ v, IsTopologicalGroup (L v)] (l : ∀ v, L v →* G) (hl : ∀ v, Continuous (l v))
  {A B D : Selmer.Action R G}
  [TopologicalSpace A.M] [DiscreteTopology A.M]
  [TopologicalSpace B.M] [DiscreteTopology B.M]
  [TopologicalSpace D.M] [DiscreteTopology D.M]
  (ha : Continuous (fun t : G × A.M => A.act t.1 t.2))
  (hb : Continuous (fun t : G × B.M => B.act t.1 t.2))
  (hd : Continuous (fun t : G × D.M => D.act t.1 t.2))
  (i : A.Hom B) (r : B.Hom D)
local instance (F : Selmer.Action R G) [TopologicalSpace F.M] [DiscreteTopology F.M] :
    IsTopologicalAddGroup F.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance (F : Selmer.Action R G) [TopologicalSpace F.M] [DiscreteTopology F.M] :
    ContinuousConstSMul R F.M := ⟨fun _ => continuous_of_discreteTopology⟩

local notation "K1[" T "]" => CompactOne G (Selmer.Action.M T) V
local notation "K2[" T "]" => CompactTwo G (Selmer.Action.M T) V L
local notation "K3[" T "]" => CompactThree G (Selmer.Action.M T) V L
local notation "d1[" T "," h "]" =>
  differentialOne R G (Selmer.Action.M T) V L l hl (Selmer.Action.act T) h
local notation "d2[" T "," h "]" =>
  differentialTwo R G (Selmer.Action.M T) V L l hl (Selmer.Action.act T) h
local notation "Z2[" T "," h "]" =>
  CompactZ2 R G (Selmer.Action.M T) V L l hl (Selmer.Action.act T) h
local notation "b2[" T "," h "]" => boundary R G (Selmer.Action.M T) V L l hl (Selmer.Action.act T) h
local notation "q2[" T "," h "]" => Submodule.mkQ (LinearMap.range b2[T,h])
local notation "Z3[" T "," h "]" => compactZ3 l hl T h
local notation "b3[" T "," h "]" => boundary3 l hl T h
local notation "q3[" T "," h "]" => Submodule.mkQ (LinearMap.range b3[T,h])

variable {i r} (h : Selmer.Action.Exact i r)
include h

lemma lift (x : Z2[D,hd]) :
    ∃ y : K2[B], k2 r L y = x.val ∧
      ∃ z : Z3[A,ha], k3 i L z.val = d2[B,hb] y := by
  obtain ⟨y,hy⟩ := k2_onto L h x.val
  have he : k3 r L (d2[B,hb] y) = 0 := by
    rw [commute2 l hl hb hd,hy]
    exact x.property
  obtain ⟨z,hz⟩ := (k3_exact L h _).mp he
  refine ⟨y,hy,⟨z,reflect3 l hl ha hb i h.inj z ?_⟩,hz⟩
  rw [hz]
  exact (b3[B,hb] y).property

lemma same {y y' : K2[B]} {z z' : Z3[A,ha]}
    (eq : k2 r L y = k2 r L y') (hz : k3 i L z.val = d2[B,hb] y)
    (hz' : k3 i L z'.val = d2[B,hb] y') :
    q3[A,ha] z = q3[A,ha] z' := by
  have e : k2 r L (y-y') = 0 := by rw [map_sub,eq,sub_self]
  obtain ⟨a,ea⟩ := (k2_exact L h _).mp e
  rw [← sub_eq_zero,← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨a,Subtype.ext (k3_inj L h ?_)⟩
  change k3 i L (d2[A,ha] a) = k3 i L (z.val-z'.val)
  rw [commute2 l hl ha hb,ea,map_sub,map_sub,hz,hz']

def choice (x : Z2[D,hd]) : compactH3 l hl A ha :=
  q3[A,ha] (lift l hl ha hb hd h x).choose_spec.2.choose

theorem read (x : Z2[D,hd]) {y : K2[B]} {z : Z3[A,ha]} (hy : k2 r L y = x.val)
    (hz : k3 i L z.val = d2[B,hb] y) : choice l hl ha hb hd h x = q3[A,ha] z :=
  same l hl ha hb h ((lift l hl ha hb hd h x).choose_spec.1.trans hy.symm)
    (lift l hl ha hb hd h x).choose_spec.2.choose_spec hz

def connectZ : Z2[D,hd] →ₗ[R] compactH3 l hl A ha where
  toFun := choice l hl ha hb hd h
  map_add' x x' := by
    obtain ⟨y,hy,z,hz⟩ := lift l hl ha hb hd h x
    obtain ⟨y',hy',z',hz'⟩ := lift l hl ha hb hd h x'
    rw [read l hl ha hb hd h x hy hz,read l hl ha hb hd h x' hy' hz',← map_add]
    exact read l hl ha hb hd h _ (y := y+y') (by rw [map_add,hy,hy']; rfl)
      (by rw [Submodule.coe_add,map_add,hz,hz',map_add])
  map_smul' t x := by
    obtain ⟨y,hy,z,hz⟩ := lift l hl ha hb hd h x
    change choice l hl ha hb hd h (t • x) = t • choice l hl ha hb hd h x
    rw [read l hl ha hb hd h x hy hz,← map_smul]
    exact read l hl ha hb hd h _ (y := t • y) (by rw [map_smul,hy]; rfl)
      (by rw [Submodule.coe_smul_of_tower,map_smul,hz,map_smul])

theorem connectZ_apply (x : Z2[D,hd]) {y : K2[B]} {z : Z3[A,ha]} (hy : k2 r L y = x.val)
    (hz : k3 i L z.val = d2[B,hb] y) :
    connectZ l hl ha hb hd h x = q3[A,ha] z := read l hl ha hb hd h x hy hz

theorem zero_on_image (x : Z2[B,hb]) :
    connectZ l hl ha hb hd h (onZ l hl hb hd r x) = 0 := by
  have hz : k3 i L (0 : Z3[A,ha]).val = d2[B,hb] x.val := by
    rw [Submodule.coe_zero,map_zero]
    exact (LinearMap.mem_ker.mp x.property).symm
  rw [connectZ_apply l hl ha hb hd h _ (y := x.val) rfl hz,map_zero]

def connect : compactH2 l hl D hd →ₗ[R] compactH3 l hl A ha :=
  (b2[D,hd]).range.liftQ (connectZ l hl ha hb hd h) (by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := k1_onto h V x
    rw [← onZ_boundary l hl hb hd r]
    exact zero_on_image l hl ha hb hd h _)

theorem connect_apply (x : Z2[D,hd]) {y : K2[B]} {z : Z3[A,ha]} (hy : k2 r L y = x.val)
    (hz : k3 i L z.val = d2[B,hb] y) :
    connect l hl ha hb hd h (q2[D,hd] x) = q3[A,ha] z :=
  connectZ_apply l hl ha hb hd h x hy hz

theorem connect_exact : Function.Exact (onH l hl hb hd r) (connect l hl ha hb hd h) := by
  intro x
  constructor
  · intro hx
    obtain ⟨x,rfl⟩ := (b2[D,hd]).range.mkQ_surjective x
    obtain ⟨y,hy,z,hz⟩ := lift l hl ha hb hd h x
    rw [connect_apply l hl ha hb hd h x hy hz] at hx
    obtain ⟨a,ha'⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    have e : d2[B,hb] (y-k2 i L a) = 0 := by
      rw [map_sub,← commute2 l hl ha hb,← hz,← ha']
      exact sub_self _
    let v : Z2[B,hb] := ⟨_,e⟩
    refine ⟨q2[B,hb] v,?_⟩
    rw [onH_cl]
    apply congrArg q2[D,hd]
    apply Subtype.ext
    change k2 r L (y-k2 i L a) = x.val
    rw [map_sub,hy,(k2_exact L h _).mpr ⟨a,rfl⟩,sub_zero]
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := (b2[B,hb]).range.mkQ_surjective y
    exact zero_on_image l hl ha hb hd h y

#print axioms connect_exact
end GlobalProof.FF.GlobalLong.Cone
end
