module

public import Unconditional.EulerPerfect
public import Unconditional.CurveEuler
public import Unconditional.BrauerCupArithmetic

@[expose] public section


/-!
# Assembly of compact duality for the actual completions

The image and injectivity statements refer only to the ordinary
localization map and to the normalized cup. Euler characteristics,
the trace and the compact order comparison are supplied here.
-/

noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
open GlobalProof.FF.GlobalLong
open LiftingAudit.FiniteSelmerExactCount
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 210000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open GlobalProof.FF.Normalize

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

def ImageAndRight (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) : Prop :=
  ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (V : Type) [Fintype V] (a : V → Point K),
      Function.Injective (fun i => (a i).v) → (∀ v, v ∈ S ↔ ∃ i, (a i).v = v) →
    ∀ (f : V → Γ) (l : ∀ i, D (a i) →* (Y).group S) (hl : ∀ i, Continuous (l i)),
      (∀ i x, l i x = (Y).proj S (f i * x.val * (f i)⁻¹)) →
    ∀ (χ : (Y).group S →* ℤ_[p]ˣ) (cχ : Continuous χ), χ.comp ((Y).proj S) = ε →
    ∀ (T B : Selmer.Action ℤ ((Y).group S)) (j : ℕ) (e : FiniteDual T B χ j)
      [TopologicalSpace T.M] [DiscreteTopology T.M]
      (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2))
      (w : Brauer.CupData l hl (fun i => trace L r (Brauer.invariants L) (a i) (f i)) T B ht cχ e),
      imageEquality l hl T B ∧ Function.Injective w.pair.flip

variable (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K]
  (c : Cross K p) (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
local notation "M" => actualModel (K:=K) F

include c in
theorem globalCup (h : ImageAndRight M r) : GlobalCup M r := by
  intro S ns V _ a inj cover f l hl eq χ cχ hχ T B j e _ _ _ _ _ ht
  have local_eq (i : V) : χ.comp (l i) = (ε).comp (D (a i)).subtype := by
    apply MonoidHom.ext
    intro x
    change χ (l i x) = ε x.val
    rw [eq,← MonoidHom.comp_apply,hχ,map_mul,map_mul,map_inv,
      mul_comm ((ε) (f i)),mul_inv_cancel_right]
  letI : TopologicalSpace B.M := ⊥
  letI : DiscreteTopology B.M := ⟨rfl⟩
  have hb : Continuous (fun x : (Y).group S × B.M => B.act x.1 x.2) :=
    GlobalLong.action_cont B
  obtain ⟨x⟩ := Brauer.cup_data F c r ns a inj cover f l hl eq χ cχ hχ T B j e ht
  obtain ⟨y⟩ := Brauer.cup_data F c r ns a inj cover f l hl eq χ cχ hχ B T j (swapDual e) hb
  obtain ⟨imT,inx⟩ := h S ns V a inj cover f l hl eq χ cχ hχ T B j e ht x
  obtain ⟨imB,iny⟩ := h S ns V a inj cover f l hl eq χ cχ hχ B T j (swapDual e) hb y
  have et := allEuler_curve F c ns j T e.finiteT e.torsionT
  have eb := allEuler_curve F c ns j B e.finiteD e.torsionD
  have bij := perfect M r c a f l hl χ cχ local_eq T B j e ht hb et eb imT imB x y inx iny
  exact ⟨Brauer.CupData.toDuality l hl _ T B ht cχ e x bij⟩

#print axioms globalCup
#check globalCup

end GlobalProof.FF.EulerGrowth
end
