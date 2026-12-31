module

public import SeedKummerCharacterLiteral

@[expose] public section


/-! The prescribed tame mark is read directly from its action on the
same radical and the same marked root of unity. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1100000
set_option quotPrecheck false
set_option hygiene false

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω]
  (n : ℕ+) (e : Additive (rootsOfUnity (n : ℕ) Ω) ≃+ ZMod n)
  (a : 𝒪[K]) (γ : Ωˣ) (hγ : (γ : Ω) ^ (n : ℕ) = algebraMap K Ω (a : K))
  (hnorm : (n : ℕ) ∣ Nat.card 𝓀[K] - 1)

theorem seedKummerCharacter_prescribed_tame_mark (τ : Gal(Ω / K))
    (hτ : τ (γ : Ω) = ((seedMarkedRoot n e : Ωˣ) : Ω) * γ) :
    seedKummerCharacter n e a γ hγ hnorm τ = 1 := by
  have hr : localKummerRatio (n : ℕ) (a : K) (γ : Ω) γ.ne_zero hγ τ =
      Additive.toMul (e.symm 1) := by
    apply Subtype.ext
    apply Units.ext
    change τ (γ : Ω) / γ = (seedMarkedRoot n e : Ωˣ)
    rw [hτ, mul_div_cancel_right₀ _ γ.ne_zero]
  change e (Additive.ofMul (localKummerRatio _ _ _ _ hγ τ)) = 1
  rw [hr]
  exact e.apply_symm_apply 1

variable [IsSepClosure K Ω]

theorem seedKummerScalarCocycle_prescribed_tame_mark (τ : Gal(Ω / K))
    (hτ : τ (γ : Ω) = ((seedMarkedRoot n e : Ωˣ) : Ω) * γ) :
    zmodCocycleHom (seedKummerScalarCocycle n e a γ hγ hnorm) τ = 1 :=
  (seedKummerScalarCocycle_value n e a γ hγ hnorm τ).trans
    (seedKummerCharacter_prescribed_tame_mark n e a γ hγ hnorm τ hτ)

#print axioms seedKummerCharacter_prescribed_tame_mark
#print axioms seedKummerScalarCocycle_prescribed_tame_mark

end LiftingAudit
