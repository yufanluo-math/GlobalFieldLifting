module

public import GlobalProof.FiniteDualityLocal
public import GlobalProof.FiniteDualityBalance

@[expose] public section


/-!
# Forgetting the auxiliary coefficient ring

All cochain formulas and additive quotients use just the abelian group.
Apply the literature statements only to actions over the integers, then
recover the additional balance from the evaluation formulas.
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
variable {R Q : Type} [CommRing R] [Group Q] [TopologicalSpace Q]
  {p j : ℕ} [Fact p.Prime] {ε : Q →* ℤ_[p]ˣ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 15000

abbrev asInt (T : Action R Q) : Selmer.Action ℤ Q where
  M := ModuleCat.of ℤ T.M
  act :=
    { toFun := fun g => (T.act g).restrictScalars ℤ
      map_one' := by ext x; change T.act 1 x = x; rw [map_one]; rfl
      map_mul' := by
        intro g h
        apply LinearEquiv.ext
        intro x
        change T.act (g*h) x = T.act g (T.act h x)
        rw [map_mul,LinearEquiv.mul_apply] }
  lc := T.lc

def asIntDual {T D : Action R Q} (e : FiniteDual T D ε j) :
    FiniteDual (asInt T) (asInt D) ε j where
  finiteT := e.finiteT
  finiteD := e.finiteD
  torsionT := e.torsionT
  torsionD := e.torsionD
  e := ⟨e.e.pair,by
    intro s x y
    change e.e.pair x (s • y) = e.e.pair (s • x) y
    rw [map_zsmul,map_zsmul,AddMonoidHom.smul_apply]⟩
  perfect := e.perfect
  twist := e.twist

theorem int_tate {inv : (Q → Q → RationalCircle) → RationalCircle}
    (h : TateCup Q ℤ ε inv) : TateCup Q R ε inv := by
  intro T D j e
  obtain ⟨t,inj,hf⟩ := h (asInt T) (asInt D) j (asIntDual e)
  refine ⟨t,inj,?_⟩
  intro x y
  exact hf x y

variable [IsTopologicalGroup Q]
def IntVanish (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (p : ℕ) : Prop :=
  ∀ (U : Selmer.Action ℤ Q) (j : ℕ), Finite U.M →
    (∀ x : U.M, p^j • x = 0) →
    ∀ [TopologicalSpace U.M] [DiscreteTopology U.M]
      (ht : Continuous (fun x : Q × U.M => U.act x.1 x.2)), FFH3Zero U ht

omit [Fact p.Prime] in
theorem int_vanish (h : IntVanish Q p) : Vanish Q p := by
  intro B _ U j fin kill top disc ht
  unfold IntVanish at h
  exact @h (asInt U) j fin kill top disc ht

variable {V : Type} {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
  [∀ i, IsTopologicalGroup (L i)] [Fintype V]
  (loc : ∀ i, L i →* Q) (hc : ∀ i, Continuous (loc i))
  (inv : ∀ i, (L i → L i → RationalCircle) → RationalCircle)

theorem int_cup (h : AdditiveCups loc hc inv ℤ ε) : AdditiveCups loc hc inv R ε := by
  intro T D j e top disc ht
  unfold AdditiveCups at h
  obtain ⟨w⟩ := @h (asInt T) (asInt D) j (asIntDual e) top disc ht
  let : TopologicalSpace (asInt T).M := top
  let : DiscreteTopology (asInt T).M := disc
  refine ⟨w.pair,w.perfect,?_⟩
  intro z y a ha kill d
  exact w.trace z y a ha kill d

#print axioms int_tate
#print axioms int_vanish
#print axioms int_cup
end GlobalProof.FF.Normalize
end
