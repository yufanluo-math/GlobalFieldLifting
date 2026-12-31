module

public import NewProof.SelmerCompactProject

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The local connecting map in the compact sequence

Use all tuples of local one-cocycles. A tuple maps to zero exactly
when its classes are the restrictions of a global class.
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
abbrev LocalOne := ∀ v, compactZ1 loc hloc T ht v
local notation "Z₁" => LocalOne loc hloc T ht


def asLocal (v : V) (x : compactZ1 loc hloc T ht v) : (atLocal loc hloc T v).cycles :=
  @cycleOne R (L v) _ _ _ _ (atLocal loc hloc T v)
    (inferInstanceAs (TopologicalSpace T.M)) (inferInstanceAs (DiscreteTopology T.M))
    (continuous_localAction R G T.M V L loc hloc T.act ht v) x.val x.property

def classes (z : Z₁) : Tuple₁ loc hloc T :=
  fun v => (atLocal loc hloc T v).cl (asLocal loc hloc T ht v (z v))

theorem classes_onto : Function.Surjective (classes loc hloc T ht) := by
  intro x
  choose z hz using fun v => (atLocal loc hloc T v).d.range.mkQ_surjective (x v)
  let t : Z₁ := fun v => ⟨@one R (L v) _ _ _ (atLocal loc hloc T v)
    (inferInstanceAs (TopologicalSpace T.M)) (z v),
    @one_closed R (L v) _ _ _ _ (atLocal loc hloc T v)
      (inferInstanceAs (TopologicalSpace T.M)) (inferInstanceAs (DiscreteTopology T.M))
      (continuous_localAction R G T.M V L loc hloc T.act ht v) (z v)⟩
  exact ⟨t,funext hz⟩

theorem δ_zero (z : Z₁) :
    D₁ z = 0 ↔ classes loc hloc T ht z ∈ Set.range (loc₁ loc hloc T) := by
  change (Submodule.Quotient.mk (ContinuousCompactObstruction.allowed R G T.M V L
    loc hloc T.act ht (fun _ => ⊤) (fun v => ⟨z v,trivial⟩)) : compactH2 loc hloc T ht) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨⟨f,t⟩,e⟩
    have h : d₁ f = 0 := congrArg (fun x : Z => x.val.1) e
    let y := cycleOne T ht f h
    refine ⟨T.cl (-y),funext fun v => ?_⟩
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨t v,?_⟩
    apply Subtype.ext
    funext a
    have he : -f (loc v a) - (T.act (loc v a) (t v) - t v) = (z v).val a :=
      congrArg (fun x : Z => x.val.2 v a) e
    change T.act (loc v a) (t v) - t v = -f (loc v a) - (z v).val a
    rw [← he]
    abel
  · rintro ⟨x,he⟩
    obtain ⟨y,rfl⟩ := T.d.range.mkQ_surjective x
    have eq (v : V) := (Submodule.Quotient.eq (atLocal loc hloc T v).d.range).mp
      (show (atLocal loc hloc T v).cl (T.resZ (loc v) (hloc v) y) =
        (atLocal loc hloc T v).cl (asLocal loc hloc T ht v (z v)) from congrFun he v)
    choose t₀ ht' using eq
    let t : V → T.M := t₀
    refine ⟨(-one T y,t),?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change d₁ (-one T y) = 0
      rw [map_neg,one_closed,neg_zero]
    · funext v
      ext a
      have he : T.act (loc v a) (t v) - t v = y.val (loc v a) - (z v).val a :=
        congrArg (fun x : (atLocal loc hloc T v).cycles => x.val a) (ht' v)
      change - -y.val (loc v a) - (T.act (loc v a) (t v) - t v) = (z v).val a
      rw [he]
      abel

#print axioms classes_onto
#print axioms δ_zero
end NewProof.Selmer.Standard.Compact
