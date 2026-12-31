module

public import Unconditional.GlobalCoLink

@[expose] public section


/-!
# Surjectivity in the compact coefficient sequence

A compact class in degree three has a local representative if ordinary H³
vanishes. If the coefficient injection kills every local H², that
representative directly furnishes a preimage under the connecting map.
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

omit [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]
  [TopologicalSpace A.M] [DiscreteTopology A.M]
  [TopologicalSpace B.M] [DiscreteTopology B.M] in
def atHom (v : V) : (atLocal l hl A v).Hom (atLocal l hl B v) where
  map := i.map
  equiv g := i.equiv (l v g)

variable {i r} (h : Selmer.Action.Exact i r)
include h
theorem connect_onto (high : H3Injective l hl A ha)
    (zero : ∀ v x, h2 (atHom l hl i v) x = 0) :
    Function.Surjective (connect l hl ha hb hd h) := by
  intro u
  obtain ⟨z,rfl⟩ := fromLocal_onto l hl A ha high u
  have lift (v : V) : ∃ b : C1 (L v) B.M,
      dOne R (L v) B.M (localAction R G B.M V L l B.act v)
        (continuous_localAction R G B.M V L l hl B.act hb v) b =
      cm i (L v × L v) (z v).val := by
    let x := asLocalTwo l hl A ha v (z v)
    exact (@cl₂_zero R (L v) _ _ _ _ (atLocal l hl B v)
      (inferInstanceAs (TopologicalSpace B.M)) (inferInstanceAs (DiscreteTopology B.M))
      (continuous_localAction R G B.M V L l hl B.act hb v)
      (z2 (atHom l hl i v) x)).mp (zero v (cl₂ (atLocal l hl A v) x))
  choose b eq using lift
  let y : K2[B] := (0,b)
  have hy : k3 i L (triples l hl A ha z).val = d2[B,hb] y := by
    apply Prod.ext
    · change cm i (G × G × G) 0 = dTwo R G B.M B.act hb 0
      rw [map_zero,map_zero]
    · funext v
      change cm i (L v × L v) (z v).val =
        restrictTwo R G B.M V L l hl v 0 +
          dOne R (L v) B.M (localAction R G B.M V L l B.act v)
            (continuous_localAction R G B.M V L l hl B.act hb v) (b v)
      rw [map_zero,zero_add,eq]
  have closed : d2[D,hd] (k2 r L y) = 0 := by
    rw [← commute2 l hl hb hd,← hy]
    exact (k3_exact L h _).mpr ⟨_,rfl⟩
  let x : Z2[D,hd] := ⟨_,closed⟩
  exact ⟨q2[D,hd] x,connect_apply l hl ha hb hd h x rfl hy⟩

#print axioms connect_onto
end GlobalProof.FF.GlobalLong.Cone
end
