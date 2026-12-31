module

public import Unconditional.GlobalQuotient

@[expose] public section


/-!
# Finite coinduction for a given collection of cochains

For a discrete-valued function on G × X with G and X compact we can
record all the right translates in the first argument using a finite
G-set. Include the orbit maps of the coefficient action in the same set.
-/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer
set_option maxHeartbeats 900000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

theorem finite_pi {X Y I : Type} [TopologicalSpace X] [Finite I]
    {f : X → I → Y} (h : ∀ i, IsLocallyConstant (fun x => f x i)) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h' : ∀ᶠ y in nhds x, ∀ i, f y i = f x i :=
    Filter.eventually_all.mpr (fun i => (h i).eventually_eq x)
  exact h'.mono fun _ hy => funext hy

theorem compact_curry {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {f : X → Y → Z} (h : IsLocallyConstant (Function.uncurry f)) : IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have h' : IsLocallyConstant (fun t : X × Y => f x t.2) :=
    h.comp_continuous (show Continuous (fun t : X × Y => (x,t.2))
      from continuous_const.prodMk continuous_snd)
  have op : IsOpen {t : X × Y | f t.1 t.2 = f x t.2} :=
    h.prodMk h' {p : Z × Z | p.1 = p.2}
  obtain ⟨u,v,hu,_,hxu,hv,huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) isCompact_univ op
    (by rintro ⟨a,b⟩ ⟨ha,_⟩; change a = x at ha; subst a; exact rfl)
  filter_upwards [hu.mem_nhds (hxu (Set.mem_singleton x))] with t ht
  exact funext fun y => huv (show (t,y) ∈ u ×ˢ v from ⟨ht,hv (Set.mem_univ y)⟩)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Finite right G-set of translates, recorded by representatives. -/
structure Window (G : Type) [Group G] [TopologicalSpace G] where
  X : Type
  fin : Finite X
  point : G → X
  pick : X → G
  sec : ∀ x, point (pick x) = x
  lc : IsLocallyConstant point
  stable : ∀ a b g, point a = point b → point (a*g) = point (b*g)

namespace Window
variable (W : Window G)

def shift (g : G) (x : W.X) := W.point (W.pick x * g)

omit [IsTopologicalGroup G] in
theorem shift_point (g a : G) : W.shift g (W.point a) = W.point (a*g) :=
  W.stable _ _ _ (W.sec _)

omit [IsTopologicalGroup G] in
theorem shift_one (x : W.X) : W.shift 1 x = x := by
  rw [shift,mul_one,W.sec]

omit [IsTopologicalGroup G] in
theorem shift_mul (g h : G) (x : W.X) :
    W.shift h (W.shift g x) = W.shift (g*h) x := by
  rw [show W.shift g x = W.point (W.pick x * g) from rfl,W.shift_point,mul_assoc]
  rfl

theorem lc_shift (x : W.X) : IsLocallyConstant (fun g => W.shift g x) :=
  W.lc.comp_continuous (continuous_const.mul continuous_id)

variable {R : Type} [CommRing R] (A : Action R G)

def act (g : G) : (W.X → A.M) ≃ₗ[R] (W.X → A.M) where
  toFun f := fun x => f (W.shift g x)
  invFun f := fun x => f (W.shift g⁻¹ x)
  left_inv f := by
    funext x
    change f (W.shift g (W.shift g⁻¹ x)) = f x
    rw [W.shift_mul,inv_mul_cancel,W.shift_one]
  right_inv f := by
    funext x
    change f (W.shift g⁻¹ (W.shift g x)) = f x
    rw [W.shift_mul,mul_inv_cancel,W.shift_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def induced : Action R G where
  M := ModuleCat.of R (W.X → A.M)
  act := {
    toFun := W.act A
    map_one' := by
      apply LinearEquiv.ext
      intro f
      exact funext fun x => congrArg f (W.shift_one x)
    map_mul' g h := by
      apply LinearEquiv.ext
      intro f
      exact funext fun x => congrArg f (W.shift_mul g h x).symm }
  lc f := by
    haveI := W.fin
    exact finite_pi (f := fun g x => f (W.shift g x)) fun x => (W.lc_shift x).comp f

theorem inducedFinite [Finite A.M] : Finite (W.induced A).M := by
  haveI := W.fin
  change Finite (W.X → A.M)
  infer_instance

theorem kill_induced (n : ℕ) (hk : ∀ x : A.M, n • x = 0) :
    ∀ x : (W.induced A).M, n • x = 0 :=
  fun x => funext fun a => hk (x a)

variable {A} (e : ∀ g x, A.act (W.pick (W.point g)) x = A.act g x)

include e

def embed : A.Hom (W.induced A) where
  map := {
    toFun x := fun a => A.act (W.pick a) x
    map_add' _ _ := funext fun a => map_add (A.act (W.pick a)) _ _
    map_smul' _ _ := funext fun a => map_smul (A.act (W.pick a)) _ _ }
  equiv g x := by
    funext a
    change A.act (W.pick a) (A.act g x) = A.act (W.pick (W.point (W.pick a * g))) x
    rw [e,map_mul]
    rfl

theorem embed_inj : Function.Injective (W.embed e).map :=
  fun _ _ h => (A.act (W.pick (W.point 1))).injective (congrFun h _)
end Window

variable [CompactSpace G] {R : Type} [CommRing R] (A : Action R G) [Finite A.M]
  {X : Type} [TopologicalSpace X] [CompactSpace X]

theorem window (f : G → X → A.M) (h : IsLocallyConstant (Function.uncurry f)) :
    ∃ W : Window G, (∀ g x, A.act (W.pick (W.point g)) x = A.act g x) ∧
      ∀ g x, f (W.pick (W.point g)) x = f g x := by
  let val := fun g => (f g,fun a => A.act g a)
  have hv : IsLocallyConstant val :=
    (compact_curry h).prodMk (finite_pi (f := fun g a => A.act g a) A.lc)
  let orb := fun g d => val (g*d)
  have ho : IsLocallyConstant orb :=
    compact_curry (hv.comp_continuous (continuous_fst.mul continuous_snd))
  let point : G → Set.range orb := Set.rangeFactorization orb
  have ps : Function.Surjective point := Set.rangeFactorization_surjective
  choose pick sec using ps
  have lp : IsLocallyConstant point := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    exact (ho.eventually_eq g).mono (fun _ hx => Subtype.ext hx)
  have st : ∀ a b g, point a = point b → point (a*g) = point (b*g) := by
    intro a b g e
    have eq : orb a = orb b := congrArg Subtype.val e
    apply Subtype.ext
    funext d
    change val (a*g*d) = val (b*g*d)
    rw [mul_assoc,mul_assoc]
    exact congrFun eq (g*d)
  have agree (g : G) : val (pick (point g)) = val g := by
    have eq : orb (pick (point g)) = orb g := congrArg Subtype.val (sec _)
    have eq' : val (pick (point g) * 1) = val (g * 1) := congrFun eq 1
    simpa only [mul_one] using eq'
  exact ⟨⟨_,ho.range_finite.to_subtype,point,pick,sec,lp,st⟩,
    fun g x => congrFun (congrArg Prod.snd (agree g)) x,
    fun g x => congrFun (congrArg Prod.fst (agree g)) x⟩
end GlobalProof.FF.GlobalLong
end
