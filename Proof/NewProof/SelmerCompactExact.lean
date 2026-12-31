module

public import NewProof.SelmerCompactDeltaThree
public import NewProof.SelmerCompactSequence

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The ordinary Poitou–Tate tail from compact duality

This uses degree two with its local transpose identity and degree
three only as an isomorphism of abelian groups. The sole remaining
high-degree fact is injectivity of H³ on restriction to the places.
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



theorem through_quotient {X Y A : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
    (q : X →+ Y) (onto : Function.Surjective q) (f : X →+ A)
    (h : ∀ x, q x = 0 → f x = 0) : ∃ g : Y →+ A, ∀ x, g (q x) = f x := by
  choose r hr using onto
  have eq (x : X) : f (r (q x)) = f x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact h _ (by rw [map_sub,hr,sub_self])
  refine ⟨AddMonoidHom.mk' (fun x => f (r x)) ?_,eq⟩
  intro x y
  have he := eq (r x + r y)
  rwa [map_add,hr,hr,map_add] at he

variable (D : Action R G)

theorem terminal (h : H3Injective loc hloc T ht)
    (duality : Nonempty (compactH3 loc hloc T ht ≃+ Char D.H0)) :
    ∃ a : Tuple₂ loc hloc T →+ Char D.H0,
      Function.Exact (loc₂ loc hloc T) a ∧ Function.Surjective a := by
  obtain ⟨E⟩ := duality
  obtain ⟨g,hg⟩ := through_quotient (Y := Tuple₂ loc hloc T) (classes₂ loc hloc T ht) (classes₂_onto loc hloc T ht)
    (fromLocal loc hloc T ht) (fun z hz => (fromLocal_zero loc hloc T ht z).mpr
      ⟨0,by rw [hz,map_zero]⟩)
  refine ⟨E.toAddMonoidHom.comp g,?_,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := classes₂_onto loc hloc T ht y
    change E (g (classes₂ loc hloc T ht z)) = 0 ↔ _
    rw [hg,map_eq_zero_iff _ E.injective]
    exact fromLocal_zero loc hloc T ht z
  · intro f
    obtain ⟨z,hz⟩ := fromLocal_onto loc hloc T ht h (E.symm f)
    exact ⟨classes₂ loc hloc T ht z,(congrArg E ((hg z).trans hz)).trans (E.apply_symm_apply f)⟩

variable [Fintype V] [Finite D.H1]
  {p j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ} {e : FiniteDual T D ε j}
  {inv : ∀ v, (L v → L v → RationalCircle) → RationalCircle}

theorem nine_term (q : CompactPT loc hloc T D inv ht e)
    (t : LocalPairings loc hloc T D)
    (formula : ∀ v, CupFormula (T := atLocal loc hloc T v) (D := atLocal loc hloc D v)
      (fun a b => e.e.pair a b) (inv v) (t v))
    (h : H3Injective loc hloc T ht)
    (duality : Nonempty (compactH3 loc hloc T ht ≃+ Char D.H0)) :
    NineTerm loc hloc T D t := by
  obtain ⟨g,h₁,h₂,h₃⟩ := sequence loc hloc T ht D q t formula
  obtain ⟨a,h₄,h₅⟩ := terminal loc hloc T ht D h duality
  exact ⟨g,a,h₁,h₂,h₃,h₄,h₅⟩

#print axioms nine_term
end NewProof.Selmer.Standard.Compact
