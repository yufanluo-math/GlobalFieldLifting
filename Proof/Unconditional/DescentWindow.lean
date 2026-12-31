module

public import Unconditional.DescentDual
public import Unconditional.DescentInduction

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

variable {Q G : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Group G] [TopologicalSpace G] {p j : ℕ} [Fact p.Prime]
    {χ : Q →* ℤ_[p]ˣ} {T B : Selmer.Action ℤ Q} (e : FiniteDual T B χ j)

omit [IsTopologicalGroup Q] in
theorem action_lc (T : Selmer.Action ℤ Q) [Finite T.M] : IsLocallyConstant T.act := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h := finite_pi (f:=fun t x => T.act t x) T.lc
  filter_upwards [h.eventually_eq g] with t ht
  exact LinearEquiv.ext (congrFun ht)

omit [IsTopologicalGroup Q] in
include e in
theorem trivializing (cχ : Continuous χ) :
    ∃ J : Subgroup Q, IsOpen (J : Set Q) ∧ (∀ g ∈ J, digits 1 χ g = 1) ∧
      (∀ g ∈ J, T.act g = 1) ∧ (∀ g ∈ J, B.act g = 1) := by
  haveI := e.finiteT
  haveI := e.finiteD
  let u := T.act.prod (B.act.prod (digits 1 χ))
  have hu : IsLocallyConstant u :=
    (action_lc T).prodMk ((action_lc B).prodMk (ff_digits_lc cχ 1))
  exact ⟨u.ker,hu {1},fun _ h => congrArg (fun t => t.2.2) (u.mem_ker.mp h),
    fun _ h => congrArg Prod.fst (u.mem_ker.mp h),fun _ h => congrArg (fun t => t.2.1) (u.mem_ker.mp h)⟩

variable {V : Type} [Finite V] {H : V → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] (l : ∀ i, H i →* Q) (hl : ∀ i, Continuous (l i))
    (W : Cosets Q G) (ht : ∀ g, T.act (W.i g) = 1) (hb : ∀ g, B.act (W.i g) = 1)
    (ec : ∀ m : ℕ, AllEuler Q ℤ (p^m)) (le : ∀ v, ∀ m : ℕ, AllEuler (H v) ℤ (p^m))

include ht hb ec le e in
theorem over_bound (step : Nat.card (Defect l hl (W.ind (trivial G p))) ≤ p) :
    Nat.card (Defect l hl (indRes W T)) ≤ Nat.card (indRes W B).H0 := by
  haveI : Finite (T.restrict W.i W.ci).M := e.finiteT
  have card : Nat.card B.M = Nat.card T.M := by
    haveI := e.finiteT
    exact (Nat.card_congr (Equiv.ofBijective _ e.perfect)).trans (char_card T.M)
  rw [over_card W (fun g y => by rw [hb]; rfl),card]
  apply induced_bound l hl W ec le step _ (j:=j) e.torsionT
  intro h
  refine ⟨0,?_⟩
  rw [pow_zero,pow_one]
  exact ht h

#print axioms over_bound
end GlobalProof.FF.Descent
end
