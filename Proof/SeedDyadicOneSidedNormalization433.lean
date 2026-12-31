module

public import SeedKummerPrescribedTameMark
public import SeedMarkedLocalScalarEvaluation
public import SeedScalarCharacterCocycle

@[expose] public section


/-! The marked quadratic scalar class is normalized against the
unramified class at the original prescribed inertia element. -/
noncomputable section

namespace LiftingAudit

open CategoryTheory GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel

attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option hygiene false

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
  (e : Additive (rootsOfUnity 2 Ω) ≃+ ZMod 2) (hnorm : 2 ∣ Nat.card 𝓀[K] - 1)

local notation "G" => Gal(Ω / K)
local notation "S" => zmodRep.{0} (G) 2
local notation "ζ" => seedMarkedRoot (2 : ℕ+) e
local notation "hζ" => seedMarkedRoot_pow (2 : ℕ+) e
local notation "hfix" => seedMarkedRoot_fixed (2 : ℕ+) e hnorm
local notation "u" => seedUnramifiedScalarCocycle (K := K) (Ω := Ω) (2 : ℕ+)
local notation "Cup" => markedLocalBrauerPairing 2 (ζ) (hζ) (hfix)
local notation "rζ" => markedRootRepHom (K := K) 2 (ζ) (hζ) (hfix)

theorem seedDyadicOneSidedNormalization433
    (a : 𝒪[K]) (ha : Irreducible a) (γ : Ωˣ) (hγ : (γ : Ω) ^ 2 = algebraMap K Ω (a : K))
    (τ : G) (hMark : τ (γ : Ω) = ((ζ : Ωˣ) : Ω) * γ) :
    ∃ (φ₀ : G) (t : cocycles (S) 1),
      unramifiedDegree K Ω φ₀ = Multiplicative.ofAdd 1 ∧
      zmodCocycleHom t φ₀ = 0 ∧ zmodCocycleHom t τ = 1 ∧
      (Cup) (cohomologyπ (S) 1 (u)) (cohomologyπ (S) 1 t) = zmodToQZ 2 1 := by
  obtain ⟨φ₀, _, hφ₀, _, htφ₀, _⟩ := exists_seedKummerCharacter_marks (2 : ℕ+) e a γ hγ hnorm ha
  let t : cocycles (S) 1 := seedKummerScalarCocycle (2 : ℕ+) e a γ hγ hnorm
  have htφ : zmodCocycleHom t φ₀ = 0 :=
    (seedKummerScalarCocycle_value (2 : ℕ+) e a γ hγ hnorm φ₀).trans htφ₀
  have htτ : zmodCocycleHom t τ = 1 :=
    seedKummerScalarCocycle_prescribed_tame_mark (2 : ℕ+) e a γ hγ hnorm τ hMark
  let a' := Units.mk0 (a : K) (coe_ne_zero_of_irreducible ha)
  have ha' : ord (a' : K) = 1 := ord_uniformizer ha
  have hTU : (Cup) (cohomologyπ (S) 1 t) (cohomologyπ (S) 1 (u)) = -zmodToQZ 2 1 := by
    refine markedScalarCup_localKummer_invariant 2 (ζ) (hζ) (hfix)
      γ a' ha' hγ t (u) (fun g => ?_)
      (fun g hg => seedUnramifiedScalarCocycle_frobenius (2 : ℕ+) g hg)
    have he : zmodCocycleHom t g = seedKummerCharacter (2 : ℕ+) e a γ hγ hnorm g :=
      seedKummerScalarCocycle_value (2 : ℕ+) e a γ hγ hnorm g
    change g (γ : Ω) = ((ζ : Ωˣ) : Ω) ^ (zmodCocycleHom t g).val * γ
    rw [he]
    exact seedKummerCharacter_action (2 : ℕ+) e a γ hγ hnorm g
  let invζ := (brauerInv K Ω).comp (cohomologyMap (rζ) 2).hom.toAddMonoidHom
  have hs := congrArg invζ (markedCharacter_cup_skew 2 (cohomologyπ (S) 1 (u)) (cohomologyπ (S) 1 t))
  rw [map_add, map_zero] at hs
  change (Cup) (cohomologyπ (S) 1 (u)) (cohomologyπ (S) 1 t) +
      (Cup) (cohomologyπ (S) 1 t) (cohomologyπ (S) 1 (u)) = 0 at hs
  rw [hTU, ← sub_eq_add_neg, sub_eq_zero] at hs
  exact ⟨φ₀, t, hφ₀, htφ, htτ, hs⟩

#print axioms seedDyadicOneSidedNormalization433

end LiftingAudit
