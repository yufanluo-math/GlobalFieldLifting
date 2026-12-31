module

public import GlobalProof.Normalize
public import GlobalProof.FFArUnramified

@[expose] public section


/-!
# A primitive for the ordinary part of a compact-global cup product

An ordinary 2-cocycle pairs with a Cartier dual 1-cocycle into the
p^j-torsion in the circle. This finite subgroup is identified with the
twisted Z/p^j in order to apply ordinary H³ vanishing.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open ValuativeRel
set_option maxRecDepth 11000
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 120000

open NewProof.Selmer.Standard.Compact
open ContinuousRingLowDegree ContinuousCompactObstruction
variable {R Q : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {p j : ℕ} [Fact p.Prime] {ε : Q →* ℤ_[p]ˣ}

def Vanish (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (p : ℕ) : Prop :=
  ∀ (B : Type) [CommRing B] (U : Action B Q) (j : ℕ), Finite U.M →
    (∀ x : U.M, p^j • x = 0) →
    ∀ [TopologicalSpace U.M] [DiscreteTopology U.M]
      (ht : Continuous (fun x : Q × U.M => U.act x.1 x.2)), FFH3Zero U ht

variable {T D : Action R Q} (e : FiniteDual T D ε j)
  (x : T.Z2) (y : D.cycles)

def triple (g h k : Q) := e.e.pair (x.val g h) (D.act (g*h) (y.val k))

omit [IsTopologicalGroup Q] in
lemma triple_killed (g h k : Q) : p^j • triple e x y g h k = 0 := by
  rw [triple,← AddMonoidHom.smul_apply,← map_nsmul,e.torsionT,map_zero]
  rfl

lemma triple_lc :
    IsLocallyConstant (fun s : Q × Q × Q => triple e x y s.1 s.2.1 s.2.2) := by
  have ha : Continuous (fun s : Q × Q × Q => (s.1,s.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hb : Continuous (fun s : Q × Q × Q => s.2.2) :=
    continuous_snd.comp continuous_snd
  exact ((x.property.1.comp_continuous ha).prodMk
    (D.lc_action (continuous_mul.comp ha)
      (y.property.1.comp_continuous hb))).comp (fun u => e.e.pair u.1 u.2)

omit [IsTopologicalGroup Q] in
lemma triple_closed (a b g h : Q) :
    cycloRep j (ε a) • triple e x y b g h - triple e x y (a*b) g h +
      triple e x y a (b*g) h - triple e x y a b (g*h) + triple e x y a b g = 0 := by
  unfold triple
  rw [← e.twist,eq_sub_of_add_eq (x.property.2 a b g).symm,y.property.2]
  simp only [map_mul,LinearEquiv.mul_apply,map_sub,map_add,
    AddMonoidHom.add_apply,AddMonoidHom.sub_apply]
  abel

set_option backward.isDefEq.respectTransparency false in
theorem primitive_cup (cont : Continuous ε) (h : Vanish Q p) :
    ∃ a : Q → Q → RationalCircle, IsLocallyConstant (Function.uncurry a) ∧
      (∀ g k, p^j • a g k = 0) ∧
      (∀ g k l, cycloRep j (ε g) • a k l - a (g*k) l + a g (k*l) - a g k =
        triple e x y g k l) := by
  let : TopologicalSpace (ZMod (p^j)) := ⊥
  let : DiscreteTopology (ZMod (p^j)) := ⟨rfl⟩
  let lc := ff_digits_lc cont j
  let U := Unified.primal (Unified.unitRep (p^j)) lc
  let c : C3 Q (ZMod (p^j)) :=
    ⟨fun s => Unified.digit (p^j) (triple e x y s.1 s.2.1 s.2.2),
      ((triple_lc e x y).comp (Unified.digit (p^j))).continuous⟩
  have he (g k l : Q) : embed (p^j) (c (g,k,l)) = triple e x y g k l :=
    Unified.embed_digit (triple_killed e x y g k l)
  have hc : closed3 U c := by
    intro a b g k
    change PadicInt.toZModPow j (ε a).val * c (b,g,k) - c (a*b,g,k) +
      c (a,b*g,k) - c (a,b,g*k) + c (a,b,g) = 0
    apply embed_inj (p^j)
    rw [map_add,map_sub,map_add,map_sub,Unified.embed_twist,he,he,he,he,he,map_zero]
    exact triple_closed e x y a b g k
  obtain ⟨w,hw⟩ := h (ZMod (p^j)) U j (inferInstanceAs (Finite (ZMod (p^j))))
    (Unified.killed (p^j)) (Unified.primal_continuous (Unified.unitRep (p^j)) lc) c hc
  have hl : IsLocallyConstant (fun s : Q × Q => (w s : ZMod (p^j))) :=
    (IsLocallyConstant.of_discrete (id : ZMod (p^j) → ZMod (p^j))).comp_continuous w.continuous
  refine ⟨fun g k => embed (p^j) (w (g,k)),hl.comp (embed (p^j)),fun _ _ =>
    Unified.embed_zero _,?_⟩
  intro g k l
  have d := DFunLike.congr_fun hw (g,k,l)
  change PadicInt.toZModPow j (ε g).val * w (k,l) - w (g*k,l) + w (g,k*l) - w (g,k) =
    c (g,k,l) at d
  rw [← Unified.embed_twist,← map_sub,← map_add,← map_sub,d,he]

#print axioms primitive_cup
end GlobalProof.FF.Normalize
end
