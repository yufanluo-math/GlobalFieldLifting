module

public import Unconditional.GlobalCoOnto
public import Unconditional.GlobalChar
public import GlobalProof.FiniteDualityBalance

@[expose] public section


/-!
# Naturality of the compact pairing and the degree-three identification

The two trace evaluations use a single primitive. This establishes
naturality even if the degree-two pairings were chosen separately.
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

open GlobalProof.FF.Normalize
variable {p j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ} [Fintype V]
  {E F U : Selmer.Action R G} (s : F.Hom E) (hc : Continuous ε) (high : Vanish G p)
  (b : FiniteDual B E ε j) (c : FiniteDual D F ε j)
  (inv : ∀ v, (L v → L v → RationalCircle) → RationalCircle)
  (P : AdditiveCup l hl inv B E hb b) (Q : AdditiveCup l hl inv D F hd c)
  (adj : ∀ x y, b.e.pair x (s.map y) = c.e.pair (r.map x) y)

include high hc adj in
theorem natural (x : compactH2 l hl B hb) (y : F.H1) :
    Q.pair (onH l hl hb hd r x) y = P.pair x (s.h1 y) := by
  obtain ⟨z,rfl⟩ := (b2[B,hb]).range.mkQ_surjective x
  obtain ⟨y,rfl⟩ := F.d.range.mkQ_surjective y
  let z' := onZ l hl hb hd r z
  obtain ⟨a,ha,kill,d⟩ := primitive_cup c (globalTwo l hl D hd z') y hc high
  have d' (g h k : G) :
      cycloRep j (ε g) • a h k - a (g*h) k + a g (h*k) - a g h =
        b.e.pair (z.val.1 (g,h)) (E.act (g*h) ((s.z y).val k)) := by
    change _ = b.e.pair (z.val.1 (g,h)) (E.act (g*h) (s.map (y.val k)))
    rw [← s.equiv,adj]
    exact d g h k
  change Q.pair (q2[D,hd] z') (F.cl y) = P.pair (q2[B,hb] z) (E.cl (s.z y))
  rw [Q.trace z' y a ha kill d,P.trace z (s.z y) a ha kill d']
  refine Finset.sum_congr rfl (fun v _ => congrArg (inv v) ?_)
  funext g h
  change _ + c.e.pair (r.map (z.val.2 v g)) (F.act (l v g) (y.val (l v h))) =
    _ + b.e.pair (z.val.2 v g) (E.act (l v g) (s.map (y.val (l v h))))
  rw [← s.equiv,adj]

variable {i r s} {t : E.Hom U} (h : Selmer.Action.Exact i r) (h' : Selmer.Action.Exact s t)

include high hc h h' adj P Q in
theorem compact_pair [Finite F.H1] [Finite U.M]
    (ha3 : H3Injective l hl A ha)
    (zero : ∀ v x, h2 (atHom l hl i v) x = 0)
    (invzero : ∀ x, t.h0 x = 0) :
    Nonempty (compactH3 l hl A ha ≃+ Char U.H0) := by
  obtain ⟨w,inj,onto⟩ := pair_tail P.pair Q.pair (onH l hl hb hd r).toAddMonoidHom
    s.h1.toAddMonoidHom h'.connecting.toAddMonoidHom P.perfect.1 Q.perfect
    (natural l hl hb hd r s hc high b c inv P Q adj) h'.exact_connecting_inc
    (connect l hl ha hb hd h).toAddMonoidHom (connect_onto l hl ha hb hd h ha3 zero)
    (connect_exact l hl ha hb hd h)
  refine ⟨AddEquiv.ofBijective w ⟨inj,onto ?_ inferInstance inferInstance⟩⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := (h'.exact_red_connecting _).mp hx
  exact invzero y

#print axioms compact_pair
end GlobalProof.FF.GlobalLong.Cone
end
