module

public import NewProof.SelmerCompactKernel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The ordinary degree-one Poitou–Tate sequence from compact duality

Transport the concrete cochain sequence through the compact pairing.
The exactness at both local H¹ and global H² is proved here.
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
local notation "Z₁" => LocalOne loc hloc T ht


theorem left_perfect {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Finite Y]
    (p : X →+ Char Y) (hp : Function.Bijective p.flip) : Function.Bijective p := by
  have inj : Function.Injective p := by
    intro x y h
    apply eval_inj
    apply AddMonoidHom.ext
    intro a
    obtain ⟨z,rfl⟩ := hp.2 a
    exact DFunLike.congr_fun h z
  have := char_finite Y
  have : Finite X := Finite.of_injective p inj
  let e : Y ≃+ Char X := AddEquiv.ofBijective p.flip hp
  refine ⟨inj,?_⟩
  intro f
  obtain ⟨x,h⟩ := NewProof.Moving.Number.finite_bidual X (f.comp e.symm.toAddMonoidHom)
  refine ⟨x,AddMonoidHom.ext fun y => ?_⟩
  have a : p x y = f (e.symm (e y)) := DFunLike.congr_fun h (e y)
  rwa [e.symm_apply_apply] at a

variable [Fintype V] (D : Action R G) [Finite D.H1]
  {p j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ} {e : FiniteDual T D ε j}
  {inv : ∀ v, (L v → L v → RationalCircle) → RationalCircle}
  (q : CompactPT loc hloc T D inv ht e) (t : LocalPairings loc hloc T D)
  (formula : ∀ v, CupFormula (T := atLocal loc hloc T v) (D := atLocal loc hloc D v)
    (fun a b => e.e.pair a b) (inv v) (t v))

include q formula in
omit [Finite D.H1] in
theorem transpose (z : Z₁) :
    q.pair (D₁ z) = sumCup loc hloc T D t (classes loc hloc T ht z) := by
  apply AddMonoidHom.ext
  intro y
  obtain ⟨y,rfl⟩ := D.d.range.mkQ_surjective y
  refine (q.transpose z y).trans ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  exact (formula v (asLocal loc hloc T ht v (z v)) (D.resZ (loc v) (hloc v) y)).symm

include q formula in
theorem sequence :
    ∃ g : Char D.H1 →+ T.H2,
    Function.Exact (loc₁ loc hloc T) (sumCup loc hloc T D t) ∧
    Function.Exact (sumCup loc hloc T D t) g ∧ Function.Exact g (loc₂ loc hloc T) := by
  let E : compactH2 loc hloc T ht ≃+ Char D.H1 :=
    AddEquiv.ofBijective q.pair (left_perfect _ q.perfect)
  have pair (z : Z₁) : E (D₁ z) = sumCup loc hloc T D t (classes loc hloc T ht z) :=
    transpose loc hloc T ht D q t formula z
  let g := (project loc hloc T ht).toAddMonoidHom.comp E.symm.toAddMonoidHom
  refine ⟨g,?_,?_,?_⟩
  · intro z
    obtain ⟨z,rfl⟩ := classes_onto loc hloc T ht z
    rw [← pair,map_eq_zero_iff _ E.injective]
    exact δ_zero loc hloc T ht z
  · intro f
    change project loc hloc T ht (E.symm f) = 0 ↔ _
    rw [project_kernel]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨classes loc hloc T ht z,by rw [← pair,hz,E.apply_symm_apply]⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨z,rfl⟩ := classes_onto loc hloc T ht z
      exact ⟨z,by rw [← pair,E.symm_apply_apply]⟩
  · intro x
    rw [project_exact loc hloc T ht x]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨E y,congrArg (project loc hloc T ht) (E.symm_apply_apply y)⟩
    · rintro ⟨y,rfl⟩
      exact ⟨E.symm y,rfl⟩

#print axioms sequence
end NewProof.Selmer.Standard.Compact
