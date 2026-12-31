module

public import MarkedFixedFrobeniusCupDyadic433
public import SeedMarkedOddScalarAtPrescribedMarks

@[expose] public section


/-! The one-sided fixed Frobenius pairing at the original prescribed
Kummer-normalized inertia, including the dyadic branch without a
mod-four hypothesis. -/
noncomputable section

namespace LiftingAudit

open CategoryTheory MonoidalCategory GroundTheory.ProfCoh GroundTheory.LocalField
  ValuativeRel
open scoped TensorProduct

attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 2100000
set_option maxRecDepth 2600
set_option quotPrecheck false
set_option hygiene false

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
  (n : ℕ+) [Fact (n : ℕ).Prime]
  (e : Additive (rootsOfUnity (n : ℕ) Ω) ≃+ ZMod n)
  (hnorm : (n : ℕ) ∣ Nat.card 𝓀[K] - 1)

local notation "G" => Gal(Ω / K)
local notation "S" => zmodRep.{0} (G) n
local notation "Z" => galUnits.{0} K Ω
local notation "ζ" => seedMarkedRoot n e
local notation "hζ" => seedMarkedRoot_pow n e
local notation "hfix" => seedMarkedRoot_fixed n e hnorm
local notation "u" => seedUnramifiedScalarCocycle (K := K) (Ω := Ω) n
local notation "rζ" => markedRootRepHom (K := K) n (ζ) (hζ) (hfix)
local notation "h₁" => (show 1 + 1 = 2 from rfl)

theorem markedFixedFrobeniusCup_prime_at_prescribed_marks433
    (hunit : IsUnit ((n : ℕ) : 𝒪[K]))
    (a : 𝒪[K]) (ha : Irreducible a) (γ : Ωˣ) (hγ : (γ : Ω) ^ (n : ℕ) = algebraMap K Ω (a : K))
    (φ τ : G) (hφ : unramifiedDegree K Ω φ = Multiplicative.ofAdd 1)
    (hτ : τ ∈ inertiaGroup K Ω) (hMark : τ (γ : Ω) = ((ζ : Ωˣ) : Ω) * γ)
    {A B : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep A] [IsDiscreteRep B]
    (μ : A ⊗ B ⟶ Z) (C : A) (hnC : (n : ℕ) • C = 0) (hC : ∀ g : G, A.ρ g C = C)
    (eval : B ⟶ (S)) (hEval : ∀ b : B, μ.hom (C ⊗ₜ[ULift.{0} ℤ] b) = (rζ).hom (eval.hom b))
    (η : cocycles B 1) :
    zmodCocycleHom (u) φ = 1 ∧
    brauerInv K Ω (cupPairing μ h₁
        (cohomologyMap (seedScalarCoefficientHom (n : ℕ) C hnC hC) 1 (cohomologyπ (S) 1 (u)))
        (cohomologyπ B 1 η)) =
      zmodToQZ n (eval.hom (degreeOneCocycleValue B η τ)).down := by
  by_cases hn : (n : ℕ) = 2
  · have h : n = (2 : ℕ+) := Subtype.ext hn
    subst n
    exact markedFixedFrobeniusCup_dyadic_at_prescribed_marks433 e hnorm hunit
      a ha γ hγ φ τ hφ hτ hMark μ C hnC hC eval hEval η
  · have hPrime : (n : ℕ).Prime := Fact.out
    have hOdd : (2 : ZMod n) ≠ 0 := by
      intro h
      have hd : (n : ℕ) ∣ 2 := (CharP.cast_eq_zero_iff (ZMod n) n 2).mp
        (by simpa only [Nat.cast_two] using h)
      exact hn ((Nat.prime_dvd_prime_iff_eq hPrime Nat.prime_two).mp hd)
    have huφ := seedUnramifiedScalarCocycle_frobenius n φ hφ
    have huτ := seedUnramifiedScalarCocycle_inertia n τ hτ
    refine ⟨huφ, ?_⟩
    rw [markedFixedVectorCup_scalarize433 n (ζ) (hζ) (hfix) hPrime.ne_one μ C hnC hC
      eval hEval, cohomologyMap_cohomologyπ, seedMarkedOddScalarFormula_at_prescribed_marks n e
      hnorm hOdd hunit a ha γ hγ φ τ hφ hτ hMark, huφ, huτ, one_mul, zero_mul, sub_zero]
    apply congrArg (zmodToQZ n)
    change (cochainOf (S) (cocycleι (S) 1 (HomologicalComplex.cyclesMap (cochainsMap eval) 1 η))
      ![τ]).down = _
    rw [cochainOf_cocycleι_cyclesMap]

#print axioms markedFixedFrobeniusCup_prime_at_prescribed_marks433

end LiftingAudit
