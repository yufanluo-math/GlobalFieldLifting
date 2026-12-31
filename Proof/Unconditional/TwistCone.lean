module

public import Unconditional.TwistEvaluation
public import Unconditional.BrauerCupData

@[expose] public section


/-!
# The compact representative of a projected two-cocycle

The second cohomology class of the extension restricts to scalar
classes. Projecting a global representative and the local primitives
to T therefore gives a compactly supported two-cocycle. The evaluation
formula for the local primitives records the scalar classes exactly.
-/
noncomputable section
namespace GlobalProof.FF.Twist
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Shapiro GlobalProof.FF.Normalize
open ContinuousRingLowDegree ContinuousCompactObstruction
set_option maxHeartbeats 1700000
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

def compact (z : (A).Z2) (u : ∀ i, (atLocal l hl (U) i).Z2)
    (b : ∀ i, L i → (A).M) (lb : ∀ i, IsLocallyConstant (b i))
    (hb : ∀ i g h, z.val (l i g) (l i h) +
      ((A).act (l i g) (b i h) - b i (g*h) + b i g) = (incl cχ e y).map ((u i).val g h)) :
    Z := by
  refine ⟨(⟨fun s => (z.val s.1 s.2).1,(z.property.1.comp Prod.fst).continuous⟩,
    fun i => ⟨fun g => (b i g).1,((lb i).comp Prod.fst).continuous⟩),?_⟩
  apply Prod.ext
  · apply ContinuousMap.ext
    rintro ⟨g,h,k⟩
    change T.act g (z.val h k).1 - (z.val (g*h) k).1 + (z.val g (h*k)).1 - (z.val g h).1 = 0
    have hz := congrArg Prod.fst (z.property.2 g h k)
    change (z.val g h).1 + (z.val (g*h) k).1 =
      T.act g (z.val h k).1 + (z.val g (h*k)).1 at hz
    rw [eq_sub_of_add_eq hz.symm]
    abel
  funext i
  apply ContinuousMap.ext
  rintro ⟨g,h⟩
  exact congrArg Prod.fst (hb i g h)

omit [IsTopologicalGroup Q] [∀ i, IsTopologicalGroup (L i)] [∀ i, TopologicalSpace (L i)]
    [TopologicalSpace T.M] [DiscreteTopology T.M] in
theorem eval_local (z : (A).Z2) (i : V) (b : L i → (A).M)
    (g h : L i) (u : (U).M)
    (hb : z.val (l i g) (l i h) +
      ((A).act (l i g) (b h) - b (g*h) + b g) = (incl cχ e y).map u) :
    -eval cχ e y (l i g * l i h) (z.val (l i g) (l i h)) -
      (PadicInt.toZModPow j (χ (l i g)).val * eval cχ e y (l i h) (b h) -
        eval cχ e y (l i (g*h)) (b (g*h)) + eval cχ e y (l i g) (b g)) -
      Shapiro.value e (b g).1 (B.act (l i g) (y.val (l i h))) = u := by
  have hx := congrArg (eval cχ e y (l i g * l i h)) hb
  rw [eval_incl,map_add,map_add,map_sub,eval_action,
    eval_mul cχ e y (l i g) (l i h) (b g)] at hx
  rw [map_mul,← neg_eq_iff_eq_neg.mpr hx]
  abel

def correction (z : (A).Z2) (b : ∀ i, L i → (A).M) (lb : ∀ i, IsLocallyConstant (b i)) :
    CompactTwo Q (ZMod (p^j)) V L :=
  (⟨fun s => eval cχ e y (s.1*s.2) (z.val s.1 s.2),
    (eval_lc cχ e y continuous_mul z.property.1).continuous⟩,
   fun i => ⟨fun g => eval cχ e y (l i g) (b i g),
    (eval_lc cχ e y (hl i) (lb i)).continuous⟩)

#print axioms compact
#print axioms eval_local
end GlobalProof.FF.Twist
end
