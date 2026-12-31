module

public import Unconditional.ShapiroScalar
public import Unconditional.EulerCurve

@[expose] public section


/-! The Euler characteristic formula for a punctured curve and the
reduction of the lifting theorem to compact duality alone. -/
noncomputable section
namespace GlobalProof.FF
open NewProof NewProof.Selmer Matrix
open scoped MatrixGroups
set_option maxRecDepth 16500
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 245000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (F : Type) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K]

include F in
theorem euler_curve (c : Cross K p) : EulerIdentity K p :=
  Shapiro.euler_from_slow F c (fun _ _ _ _ c' => EulerGrowth.slowTower F c')

include F in
theorem allEuler_curve (c : Cross K p) {S : Finset (FinPrime K)} (hn : S.Nonempty) (j : ℕ) :
    GlobalLong.AllEuler ((places K).group S) ℤ (p^j) := by
  intro T f h
  obtain ⟨f₁,card⟩ := euler_curve F c S hn T j f h
  exact ⟨f,f₁,card⟩

variable {k : Type} [Field k] [Finite k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
    {n : ℕ} {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}

theorem curve_from_cup (hne : ringChar K ≠ p)
    (du : EulerGrowth.GlobalCup (actualModel (K:=K) F)
      (Classical.choice (Normalize.rootSequence (K:=K) (p:=p) ⟨function_char F,hne⟩)))
    (hc : Continuous ρ) : Conclusion p ρ :=
  curve_from_global F hne du (euler_curve F ⟨function_char F,hne⟩) hc

#print axioms euler_curve
#print axioms allEuler_curve
#print axioms curve_from_cup
#check curve_from_cup
end GlobalProof.FF
end
