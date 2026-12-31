module

public import Unconditional.GlobalCo

@[expose] public section


/-! Functoriality of the compact differentials and the classes in degree two. -/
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

theorem commute1 (x : K1[A]) :
    k2 i L (d1[A,ha] x) = d1[B,hb] (k1 i V x) := by
  apply Prod.ext
  · ext ⟨g,h⟩
    change i.map (A.act g (x.1 h) - x.1 (g*h) + x.1 g) =
      B.act g (i.map (x.1 h)) - i.map (x.1 (g*h)) + i.map (x.1 g)
    rw [map_add,map_sub,i.equiv]
  · funext v
    apply ContinuousMap.ext
    intro g
    change i.map (-(x.1 (l v g)) - (A.act (l v g) (x.2 v) - x.2 v)) =
      -(i.map (x.1 (l v g))) - (B.act (l v g) (i.map (x.2 v)) - i.map (x.2 v))
    rw [map_sub,map_neg,map_sub,i.equiv]

theorem commute2 (x : K2[A]) :
    k3 i L (d2[A,ha] x) = d2[B,hb] (k2 i L x) := by
  apply Prod.ext
  · ext ⟨g,h,k⟩
    change i.map (A.act g (x.1 (h,k)) - x.1 (g*h,k) + x.1 (g,h*k) - x.1 (g,h)) =
      B.act g (i.map (x.1 (h,k))) - i.map (x.1 (g*h,k)) +
        i.map (x.1 (g,h*k)) - i.map (x.1 (g,h))
    rw [map_sub,map_add,map_sub,i.equiv]
  · funext v
    ext ⟨g,h⟩
    change i.map (x.1 (l v g,l v h) +
      (A.act (l v g) (x.2 v h) - x.2 v (g*h) + x.2 v g)) =
      i.map (x.1 (l v g,l v h)) + (B.act (l v g) (i.map (x.2 v h)) -
        i.map (x.2 v (g*h)) + i.map (x.2 v g))
    rw [map_add,map_add,map_sub,i.equiv]

def onZ : Z2[A,ha] →ₗ[R] Z2[B,hb] :=
  (k2 i L).restrict (by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← commute2 l hl ha hb,hx,map_zero])

theorem onZ_boundary (x : K1[A]) :
    onZ l hl ha hb i (b2[A,ha] x) = b2[B,hb] (k1 i V x) :=
  Subtype.ext (commute1 l hl ha hb i x)

def onH : compactH2 l hl A ha →ₗ[R] compactH2 l hl B hb :=
  (b2[A,ha]).range.mapQ (b2[B,hb]).range (onZ l hl ha hb i) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(onZ_boundary l hl ha hb i x).symm⟩)

theorem onH_cl (x : Z2[A,ha]) :
    onH l hl ha hb i (q2[A,ha] x) = q2[B,hb] (onZ l hl ha hb i x) := rfl

theorem reflect3 (hi : Function.Injective i.map) (x : K3[A])
    (hx : k3 i L x ∈ Z3[B,hb]) : x ∈ Z3[A,ha] := by
  constructor
  · intro g h k t
    apply hi
    rw [map_add,map_sub,map_add,map_sub,i.equiv,map_zero]
    exact hx.1 g h k t
  · intro v
    ext ⟨g,h,k⟩
    change A.act (l v g) (x.2 v (h,k)) - x.2 v (g*h,k) +
      x.2 v (g,h*k) - x.2 v (g,h) = x.1 (l v g,l v h,l v k)
    apply hi
    rw [map_sub,map_add,map_sub,i.equiv]
    exact DFunLike.congr_fun (hx.2 v) (g,h,k)

end GlobalProof.FF.GlobalLong.Cone
end
