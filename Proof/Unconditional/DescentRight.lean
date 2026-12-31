module

public import Unconditional.DescentDiagonal
public import Unconditional.DescentTest
public import Unconditional.TwistDetect
public import Unconditional.EulerAssemble

@[expose] public section


noncomputable section
namespace GlobalProof.FF.Descent
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth GlobalProof.FF.Normalize
open GlobalProof.FF.Shapiro LiftingAudit.FiniteSelmerExactCount
attribute [local instance 2500] Submodule.module
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
    (c : Cross K p) (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    {S : Finset (FinPrime K)} (ns : S.Nonempty) {V : Type} [Fintype V]
    (a : V → Point K) (inj : Function.Injective (fun i => (a i).v))
    (cover : ∀ v, v ∈ S ↔ ∃ i, (a i).v = v)
    (f : V → Gal(AlgebraicClosure K/K)) (l : ∀ i, D (a i) →* (GlobalProof.FF.places K).group S)
    (hl : ∀ i, Continuous (l i))
    (eq : ∀ i x, l i x = (GlobalProof.FF.places K).proj S (f i * x.val * (f i)⁻¹))
    {χ : (GlobalProof.FF.places K).group S →* ℤ_[p]ˣ} (cχ : Continuous χ)
    (hχ : χ.comp ((GlobalProof.FF.places K).proj S) = NewProof.Local.cyclotomic K (AlgebraicClosure K) p)
    {T B : Selmer.Action ℤ ((GlobalProof.FF.places K).group S)} {j : ℕ}
    (e : FiniteDual T B χ j)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
local notation "M₀" => actualModel (K:=K) F
local notation "ι₀" => fun i => Normalize.trace M₀ r (Brauer.invariants M₀) (a i) (f i)

include c ns inj cover eq hχ in
theorem right_injective [TopologicalSpace T.M] [DiscreteTopology T.M]
    (ht : Continuous (fun x : (GlobalProof.FF.places K).group S × T.M => T.act x.1 x.2))
    (w : Brauer.CupData l hl ι₀ T B ht cχ e) : Function.Injective w.pair.flip := by
  haveI := populated ns a cover
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨y,rfl⟩ := cl_onto B z
  by_contra hy
  let U := Twist.unit cχ j
  have fu : Finite U.M := inferInstanceAs (Finite (ZMod (p^j)))
  have ku : ∀ u : U.M, p^j • u = 0 := unit_kill cχ j
  let d := dualPair U ku fu cχ
  let A := Twist.extension cχ e y
  let b := dualPair A (Twist.ext_kill cχ e y) (Twist.ext_finite cχ e y) cχ
  haveI := finite_tuple l hl (fun v => Brauer.local_euler M₀ c (a v) j) fu ku
  obtain ⟨P,s⟩ := curve_pair F c r ns a inj cover f l hl eq cχ hχ d
  obtain ⟨R,t⟩ := curve_pair F c r ns a inj cover f l hl eq cχ hχ b
  have dg := curve_diag F c r ns a inj cover f l hl eq cχ hχ b t
  obtain ⟨x,u,hx,ne⟩ := witness l hl ι₀ cχ e y d b s t dg hy
  obtain ⟨v,hv⟩ := Twist.detect l hl ht cχ e y w x u hx
  exact (neg_ne_zero.mpr ne) (hv.symm.trans (DFunLike.congr_fun hz v))

include c in
theorem image_and_right : ImageAndRight M₀ r := by
  intro S' hn I _ a' hi hc f' l' hl' he χ' hχ' eq' A C m d _ _ ha w
  exact ⟨curve_image F c r hn a' hi hc f' l' hl' he hχ' eq' d,
    right_injective F c r hn a' hi hc f' l' hl' he hχ' eq' d ha w⟩

include c in
theorem compact_duality : GlobalCup M₀ r :=
  globalCup F c r (image_and_right F c r)

#print axioms right_injective
#print axioms image_and_right
#print axioms compact_duality
#check compact_duality
end GlobalProof.FF.Descent
end
