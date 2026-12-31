module

public import Unconditional.GlobalLong
public import NewProof.SelmerCompactDeltaThree

@[expose] public section


/-! Change of coefficients on the three compact cochain groups. -/
noncomputable section
namespace GlobalProof.FF.GlobalLong.Cone
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {V : Type} {L : V → Type} [∀ v, TopologicalSpace (L v)]
  {A B D : Selmer.Action R G}
  [TopologicalSpace A.M] [DiscreteTopology A.M]
  [TopologicalSpace B.M] [DiscreteTopology B.M]
  [TopologicalSpace D.M] [DiscreteTopology D.M]
  (i : A.Hom B) (r : B.Hom D)
local instance (F : Selmer.Action R G) [TopologicalSpace F.M] [DiscreteTopology F.M] :
    IsTopologicalAddGroup F.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance (F : Selmer.Action R G) [TopologicalSpace F.M] [DiscreteTopology F.M] :
    ContinuousConstSMul R F.M := ⟨fun _ => continuous_of_discreteTopology⟩

def cm (i : A.Hom B) (X : Type) [TopologicalSpace X] : C(X,A.M) →ₗ[R] C(X,B.M) where
  toFun f := ⟨i.map ∘ f,continuous_of_discreteTopology.comp f.continuous⟩
  map_add' f g := ContinuousMap.ext (fun x => map_add i.map (f x) (g x))
  map_smul' s f := ContinuousMap.ext (fun x => map_smul i.map s (f x))

def k1 (i : A.Hom B) (V : Type) : CompactOne G A.M V →ₗ[R] CompactOne G B.M V where
  toFun x := (cm i G x.1,fun v => i.map (x.2 v))
  map_add' x y := Prod.ext (map_add (cm i _) x.1 y.1) (funext fun v => map_add i.map (x.2 v) (y.2 v))
  map_smul' s x := Prod.ext (map_smul (cm i _) s x.1) (funext fun v => map_smul i.map s (x.2 v))

def k2 (i : A.Hom B) (L : V → Type) [∀ v, TopologicalSpace (L v)] : CompactTwo G A.M V L →ₗ[R] CompactTwo G B.M V L where
  toFun x := (cm i _ x.1,fun v => cm i (L v) (x.2 v))
  map_add' x y := Prod.ext (map_add (cm i _) x.1 y.1) (funext fun v => map_add (cm i _) (x.2 v) (y.2 v))
  map_smul' s x := Prod.ext (map_smul (cm i _) s x.1) (funext fun v => map_smul (cm i _) s (x.2 v))

def k3 (i : A.Hom B) (L : V → Type) [∀ v, TopologicalSpace (L v)] : CompactThree G A.M V L →ₗ[R] CompactThree G B.M V L where
  toFun x := (cm i _ x.1,fun v => cm i (L v × L v) (x.2 v))
  map_add' x y := Prod.ext (map_add (cm i _) x.1 y.1) (funext fun v => map_add (cm i _) (x.2 v) (y.2 v))
  map_smul' s x := Prod.ext (map_smul (cm i _) s x.1) (funext fun v => map_smul (cm i _) s (x.2 v))

variable {i r} (h : Selmer.Action.Exact i r)
include h

omit [TopologicalSpace D.M] [DiscreteTopology D.M] in
theorem cm_inj (X : Type) [TopologicalSpace X] : Function.Injective (cm i X) := by
  intro f g e
  exact ContinuousMap.ext fun x => h.inj (DFunLike.congr_fun e x)

omit [TopologicalSpace A.M] [DiscreteTopology A.M] in
theorem cm_onto (X : Type) [TopologicalSpace X] : Function.Surjective (cm r X) := by
  choose l hl using h.onto
  intro f
  exact ⟨⟨l ∘ f,continuous_of_discreteTopology.comp f.continuous⟩,
    ContinuousMap.ext (fun x => hl (f x))⟩

theorem cm_exact (X : Type) [TopologicalSpace X] : Function.Exact (cm i X) (cm r X) := by
  intro f
  constructor
  · intro hf
    have he (x : X) : ∃ a, i.map a = f x := (h.exact _).mp (DFunLike.congr_fun hf x)
    choose a ha using he
    have lc : IsLocallyConstant a := by
      apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro x
      filter_upwards [((IsLocallyConstant.iff_continuous _).mpr f.continuous).eventually_eq x]
        with y hy
      exact h.inj ((ha y).trans (hy.trans (ha x).symm))
    exact ⟨⟨a,lc.continuous⟩,ContinuousMap.ext ha⟩
  · rintro ⟨x,rfl⟩
    exact ContinuousMap.ext fun _ => h.zero _

omit [TopologicalSpace A.M] [DiscreteTopology A.M] in
theorem k1_onto (V : Type) : Function.Surjective (k1 r V) := by
  intro x
  obtain ⟨f,hf⟩ := cm_onto h G x.1
  choose g hg using fun v => h.onto (x.2 v)
  exact ⟨(f,g),Prod.ext hf (funext hg)⟩

variable (L)

omit [TopologicalSpace A.M] [DiscreteTopology A.M] in
theorem k2_onto : Function.Surjective (k2 r L) := by
  intro x
  obtain ⟨f,hf⟩ := cm_onto h _ x.1
  choose g hg using fun v => cm_onto h (L v) (x.2 v)
  exact ⟨(f,g),Prod.ext hf (funext hg)⟩

omit [TopologicalSpace D.M] [DiscreteTopology D.M] in
theorem k3_inj : Function.Injective (k3 i L) := by
  intro a b e
  exact Prod.ext (cm_inj h _ (congrArg Prod.fst e))
    (funext fun v => cm_inj h _ (congrFun (congrArg Prod.snd e) v))

theorem k2_exact : Function.Exact (k2 i L) (k2 r L) := by
  intro x
  constructor
  · intro hx
    obtain ⟨f,hf⟩ := (cm_exact h _ _).mp (congrArg Prod.fst hx)
    choose g hg using fun v => (cm_exact h (L v) (x.2 v)).mp (congrFun (congrArg Prod.snd hx) v)
    exact ⟨(f,g),Prod.ext hf (funext hg)⟩
  · rintro ⟨x,rfl⟩
    exact Prod.ext ((cm_exact h _ _).mpr ⟨x.1,rfl⟩)
      (funext fun v => (cm_exact h _ _).mpr ⟨x.2 v,rfl⟩)

theorem k3_exact : Function.Exact (k3 i L) (k3 r L) := by
  intro x
  constructor
  · intro hx
    obtain ⟨f,hf⟩ := (cm_exact h _ _).mp (congrArg Prod.fst hx)
    choose g hg using fun v =>
      (cm_exact h (L v × L v) (x.2 v)).mp (congrFun (congrArg Prod.snd hx) v)
    exact ⟨(f,g),Prod.ext hf (funext hg)⟩
  · rintro ⟨x,rfl⟩
    exact Prod.ext ((cm_exact h _ _).mpr ⟨x.1,rfl⟩)
      (funext fun v => (cm_exact h _ _).mpr ⟨x.2 v,rfl⟩)

end GlobalProof.FF.GlobalLong.Cone
end
