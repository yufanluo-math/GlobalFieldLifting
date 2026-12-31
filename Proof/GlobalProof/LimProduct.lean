module

public import GlobalProof.LimCocycles
public import GlobalProof.LimThird

@[expose] public section


/-!
# The compact cup product in degree three

We use the module (ℤ/p^j)(1) with the actual cyclotomic character.
Both components of a compact cup are explicit continuous maps. The
cochain identity below proves that the local term after removing the
global boundary has a positive sign.
-/
noncomputable section
namespace GlobalProof.FF.Lim
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Normalize
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

variable {R Q : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {p j : ℕ} [Fact p.Prime] {ε : Q →* ℤ_[p]ˣ}
  {V : Type} {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)]
  {loc : ∀ i, L i →* Q} {hc : ∀ i, Continuous (loc i)}
  {T D : Action R Q} [TopologicalSpace T.M] [DiscreteTopology T.M]
  {ht : Continuous (fun x : Q × T.M => T.act x.1 x.2)}
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R T.M := ⟨fun _ => continuous_of_discreteTopology⟩
local instance (m : ℕ) : TopologicalSpace (ZMod m) := ⊥
local instance (m : ℕ) : DiscreteTopology (ZMod m) := ⟨rfl⟩
local notation "Z" => CompactZ2 R Q T.M V L loc hc T.act ht
local notation "A" => ZMod (p^j)
variable (cε : Continuous ε) (e : FiniteDual T D ε j)
local notation "U" => Unified.primal (Unified.unitRep (p^j)) (ff_digits_lc cε j)
local notation "cu" => Unified.primal_continuous (Unified.unitRep (p^j)) (ff_digits_lc cε j)

def globalTerm (z : Z) (y : D.cycles) : C3 Q A :=
  ⟨fun s => Unified.digit (p^j)
     (triple e (globalTwo loc hc T ht z) y s.1 s.2.1 s.2.2),
    ((triple_lc e (globalTwo loc hc T ht z) y).comp (Unified.digit (p^j))).continuous⟩

def localTerm (z : Z) (y : D.cycles) (i : V) : C2 (L i) A :=
  ⟨fun s => Unified.digit (p^j) (localCup e z y i s.1 s.2),
    ((localCup_lc e z y i).comp (Unified.digit (p^j))).continuous⟩

theorem eval_global (z : Z) (y : D.cycles) (g h k : Q) :
    embed (p^j) (globalTerm e z y (g,h,k)) =
      triple e (globalTwo loc hc T ht z) y g h k :=
  Unified.embed_digit (triple_killed e (globalTwo loc hc T ht z) y g h k)

theorem eval_local (z : Z) (y : D.cycles) (i : V) (g h : L i) :
    embed (p^j) (localTerm e z y i (g,h)) = localCup e z y i g h :=
  Unified.embed_digit (localCup_killed e z y i g h)

def product (z : Z) (y : D.cycles) : cycles loc hc U cu := by
  refine ⟨(globalTerm e z y,localTerm e z y),(cycles_iff loc hc U cu _).mpr ⟨?_,?_⟩⟩
  · intro a b g h
    change PadicInt.toZModPow j (ε a).val * globalTerm e z y (b,g,h) -
      globalTerm e z y (a*b,g,h) + globalTerm e z y (a,b*g,h) -
      globalTerm e z y (a,b,g*h) + globalTerm e z y (a,b,g) = 0
    apply embed_inj (p^j)
    rw [map_add,map_sub,map_add,map_sub,Unified.embed_twist,eval_global,eval_global,
      eval_global,eval_global,eval_global,map_zero]
    exact triple_closed e (globalTwo loc hc T ht z) y a b g h
  · intro i
    apply ContinuousMap.ext
    rintro ⟨g,h,k⟩
    change PadicInt.toZModPow j (ε (loc i g)).val * localTerm e z y i (h,k) -
      localTerm e z y i (g*h,k) + localTerm e z y i (g,h*k) -
      localTerm e z y i (g,h) = -globalTerm e z y (loc i g,loc i h,loc i k)
    apply embed_inj (p^j)
    rw [map_sub,map_add,map_sub,Unified.embed_twist,eval_local,eval_local,eval_local,
      eval_local,map_neg,eval_global]
    exact localCup_differential e z y i g h k

/-- The local class representing a compact cup after subtracting d(a,0). -/
theorem remove_global (z : Z) (y : D.cycles) (a : Q → Q → RationalCircle)
    (ha : IsLocallyConstant (Function.uncurry a)) (kill : ∀ g h, p^j • a g h = 0)
    (d : ∀ g h k, cycloRep j (ε g) • a h k - a (g*h) k + a g (h*k) - a g h =
      e.e.pair (z.val.1 (g,h)) (D.act (g*h) (y.val k))) :
    ∃ x : cycles loc hc U cu, x.val.1 = 0 ∧
      (delta loc hc U cu).range.mkQ (product cε e z y) = (delta loc hc U cu).range.mkQ x ∧
      ∀ i (g h : L i), embed (p^j) (x.val.2 i (g,h)) =
        a (loc i g) (loc i h) + localCup e z y i g h := by
  let b : C2 Q A :=
    ⟨fun s => Unified.digit (p^j) (a s.1 s.2),(ha.comp (Unified.digit (p^j))).continuous⟩
  have eb (g h : Q) : embed (p^j) (b (g,h)) = a g h := Unified.embed_digit (kill g h)
  have db : dTwo A Q A (U).act cu b = globalTerm e z y := by
    apply ContinuousMap.ext
    rintro ⟨g,h,k⟩
    change PadicInt.toZModPow j (ε g).val * b (h,k) - b (g*h,k) + b (g,h*k) - b (g,h) =
      globalTerm e z y (g,h,k)
    apply embed_inj (p^j)
    rw [map_sub,map_add,map_sub,Unified.embed_twist,eb,eb,eb,eb,eval_global]
    exact d g h k
  let q := product cε e z y
  let u := delta loc hc U cu (b,0)
  refine ⟨q - u,?_,?_,?_⟩
  · change globalTerm e z y - dTwo A Q A (U).act cu b = 0
    exact sub_eq_zero.mpr db.symm
  · rw [map_sub,show (delta loc hc U cu).range.mkQ u = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨(b,0),rfl⟩,sub_zero]
  · intro i g h
    change embed (p^j) (localTerm e z y i (g,h) - u.val.2 i (g,h)) = _
    have hu : u.val.2 i = -(restrictTwo A Q A V L loc hc i b) := by
      unfold u
      rw [delta_formula]
      simp only [Pi.zero_apply,map_zero,sub_zero]
    rw [hu]
    change embed (p^j) (localTerm e z y i (g,h) - -b (loc i g,loc i h)) = _
    rw [sub_neg_eq_add,map_add,eval_local,eb,add_comm]

#print axioms product
#print axioms remove_global
end GlobalProof.FF.Lim
end
