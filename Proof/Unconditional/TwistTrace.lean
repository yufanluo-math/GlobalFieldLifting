module

public import Unconditional.TwistCone

@[expose] public section


/-!
# The compact cup as a tuple of scalar classes

Subtract the cup from the differential of the evaluation cochain.
The global coordinate cancels. The local coordinates are precisely
the chosen scalar representatives, with no additional coboundary.
-/
noncomputable section
namespace GlobalProof.FF.Twist
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Shapiro GlobalProof.FF.Normalize
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option maxHeartbeats 2300000
set_option maxRecDepth 15500
set_option synthInstance.maxHeartbeats 185000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {p j : ℕ} [Fact p.Prime] {χ : Q →* ℤ_[p]ˣ}
    {V : Type} {L : V → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
    [∀ i, IsTopologicalGroup (L i)]
    (l : ∀ i, L i →* Q) (hl : ∀ i, Continuous (l i))
    {T B : Selmer.Action ℤ Q} [TopologicalSpace T.M] [DiscreteTopology T.M]
    (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2))
    (cχ : Continuous χ) (e : FiniteDual T B χ j) (y : B.cycles)
local instance : IsTopologicalAddGroup T.M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul ℤ T.M := ⟨fun _ => continuous_of_discreteTopology⟩
local instance (m : ℕ) : TopologicalSpace (ZMod m) := ⊥
local instance (m : ℕ) : DiscreteTopology (ZMod m) := ⟨rfl⟩
local notation "U" => unit cχ j
local notation "A" => extension cχ e y
local notation "Z" => CompactZ2 ℤ Q T.M V L l hl T.act ht

local notation "R" => Unified.primal (Unified.unitRep (p^j)) (ff_digits_lc cχ j)
local notation "cr" => Unified.primal_continuous (Unified.unitRep (p^j)) (ff_digits_lc cχ j)
local notation "δ" => Lim.delta l hl R cr
local notation "cls" => ConeClass.cl ℤ Q T.M V L l hl T.act ht

theorem local_trace [Fintype V] {inv : ∀ i, (L i → L i → RationalCircle) → RationalCircle}
    (w : Brauer.CupData l hl inv T B ht cχ e)
    (z : (A).Z2) (u : ∀ i, (atLocal l hl (U) i).Z2)
    (b : ∀ i, L i → (A).M) (lb : ∀ i, IsLocallyConstant (b i))
    (hb : ∀ i g h, z.val (l i g) (l i h) +
      ((A).act (l i g) (b i h) - b i (g*h) + b i g) = (incl cχ e y).map ((u i).val g h)) :
    ∃ t : compactH2 l hl T ht,
      w.pair t (B.cl y) = -(∑ i, inv i (fun g h => embed (p^j) ((u i).val g h))) := by
  let t := compact l hl ht cχ e y z u b lb hb
  let d := correction l hl cχ e y z b lb
  let cup := Lim.product cχ e t y
  let q := δ d - cup
  have qg : q.val.1 = 0 := by
    apply ContinuousMap.ext
    rintro ⟨g,h,k⟩
    exact sub_eq_zero.mpr (eval_cocycle cχ e y z g h k)
  have ql (i : V) (g h : L i) : q.val.2 i (g,h) = (u i).val g h := by
    change (δ d).val.2 i (g,h) - cup.val.2 i (g,h) = (u i).val g h
    rw [Lim.delta_formula]
    exact eval_local l cχ e y z i (b i) g h _ (hb i g h)
  have dq : (δ).range.mkQ q = - (δ).range.mkQ cup := by
    dsimp only [q]
    rw [map_sub,show (δ).range.mkQ (δ d) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨d,rfl⟩,zero_sub]
  refine ⟨cls t,?_⟩
  have h := w.local_sum q qg
  rw [dq,map_neg] at h
  rw [w.cup,← neg_eq_iff_eq_neg]
  refine h.trans (Finset.sum_congr rfl (fun i _ => congrArg (inv i) ?_))
  exact funext fun g => funext fun k => congrArg (embed (p^j)) (ql i g k)

#print axioms local_trace
end GlobalProof.FF.Twist
end
