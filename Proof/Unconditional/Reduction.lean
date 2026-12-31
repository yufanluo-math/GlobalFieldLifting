module

public import Unconditional.GlobalArithmetic
public import Unconditional.EulerTate
public import Unconditional.EulerInputs
public import Unconditional.FrobRosen
public import GlobalProof.ProgressionCurve

@[expose] public section


/-! Only the two global statements occur in this intermediate reduction. -/
noncomputable section
namespace GlobalProof.FF
open NewProof NewProof.Selmer Matrix
open scoped MatrixGroups
set_option maxRecDepth 18000
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 290000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

def EulerIdentity (K : Type) [Field K] (p : ℕ) : Prop :=
  ∀ S : Finset (FinPrime K), S.Nonempty →
  ∀ (T : Selmer.Action ℤ ((places K).group S)) (j : ℕ), Finite T.M →
    (∀ x : T.M, p^j • x = 0) →
    Finite T.H1 ∧ Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0

theorem fromGlobal (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    (du : EulerGrowth.GlobalCup L r) (ec : EulerIdentity K p) : Lim.Facts L r where
  data := ⟨Brauer.invariants L,Brauer.inj L,Brauer.rule L p,Euler.localTate L r,du⟩
  localEuler := fun v T _ fin _ _ hu => Euler.of_model (L (base v)) T fin hu
  globalEuler := fun S hn T j fin kill _ => ec S hn T j fin kill

variable {k : Type} [Field k] [Finite k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
    {n : ℕ} {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}

theorem curve_from_global (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (hne : ringChar K ≠ p)
    (du : EulerGrowth.GlobalCup (actualModel (K:=K) F)
      (Classical.choice (Normalize.rootSequence (K:=K) (p:=p) ⟨function_char F,hne⟩)))
    (ec : EulerIdentity K p) (hc : Continuous ρ) : Conclusion p ρ := by
  have c : Cross K p := ⟨function_char F,hne⟩
  exact curve_1_1_progression F hne (Count.rosen913A F)
    ((fromGlobal _ _ du ec).arithmetic c F) hc

#print axioms curve_from_global
#check curve_from_global
end GlobalProof.FF
end
