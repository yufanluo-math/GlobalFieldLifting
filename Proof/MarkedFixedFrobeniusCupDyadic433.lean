module

public import MarkedFixedFrobeniusScalarCup433
public import SeedDyadicOneSidedNormalization433
public import SeedAuxiliaryLocalH1

@[expose] public section


/-! The fixed-vector test uses the canonical unramified class and the
prescribed quadratic inertia mark, including at residue norm 3 mod 4. -/

noncomputable section

namespace LiftingAudit

open CategoryTheory MonoidalCategory GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel
open scoped TensorProduct

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 2100000
set_option quotPrecheck false
set_option hygiene false

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
  (e : Additive (rootsOfUnity 2 Ω) ≃+ ZMod 2) (hnorm : 2 ∣ Nat.card 𝓀[K] - 1)

local notation "G" => Gal(Ω / K)
local notation "S" => zmodRep.{0} (G) 2
local notation "Z" => galUnits.{0} K Ω
local notation "ζ" => seedMarkedRoot (2 : ℕ+) e
local notation "hζ" => seedMarkedRoot_pow (2 : ℕ+) e
local notation "hfix" => seedMarkedRoot_fixed (2 : ℕ+) e hnorm
local notation "u" => seedUnramifiedScalarCocycle (K := K) (Ω := Ω) (2 : ℕ+)
local notation "Cup" => markedLocalBrauerPairing 2 (ζ) (hζ) (hfix)
local notation "rζ" => markedRootRepHom (K := K) 2 (ζ) (hζ) (hfix)
local notation "h₁" => (show 1 + 1 = 2 from rfl)

theorem markedFixedFrobeniusCup_dyadic_at_prescribed_marks433
    (hunit : IsUnit (2 : 𝒪[K]))
    (a : 𝒪[K]) (ha : Irreducible a) (γ : Ωˣ) (hγ : (γ : Ω) ^ 2 = algebraMap K Ω (a : K))
    (φ τ : G) (hφ : unramifiedDegree K Ω φ = Multiplicative.ofAdd 1)
    (hτ : τ ∈ inertiaGroup K Ω) (hMark : τ (γ : Ω) = ((ζ : Ωˣ) : Ω) * γ)
    {A B : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep A] [IsDiscreteRep B]
    (μ : A ⊗ B ⟶ Z) (C : A) (hnC : 2 • C = 0) (hC : ∀ g : G, A.ρ g C = C)
    (eval : B ⟶ (S)) (hEval : ∀ b : B, μ.hom (C ⊗ₜ[ULift.{0} ℤ] b) = (rζ).hom (eval.hom b))
    (η : cocycles B 1) :
    zmodCocycleHom (u) φ = 1 ∧
    brauerInv K Ω (cupPairing μ h₁
        (cohomologyMap (seedScalarCoefficientHom 2 C hnC hC) 1 (cohomologyπ (S) 1 (u)))
        (cohomologyπ B 1 η)) =
      zmodToQZ 2 (eval.hom (degreeOneCocycleValue B η τ)).down := by
  refine ⟨seedUnramifiedScalarCocycle_frobenius (2 : ℕ+) φ hφ, ?_⟩
  obtain ⟨φ₀, t, hφ₀, htφ, htτ, hUT⟩ :=
    seedDyadicOneSidedNormalization433 e hnorm a ha γ hγ τ hMark
  have huφ₀ := seedUnramifiedScalarCocycle_frobenius (2 : ℕ+) φ₀ hφ₀
  have huτ := seedUnramifiedScalarCocycle_inertia (2 : ℕ+) τ hτ
  have hcard := seedAuxiliaryLocalH1_finite_and_card (S) (n := 2) hunit
    (nsmul_zmodRep_eq_zero (G) 2) (fun _ _ => rfl) hnorm
  let : Finite (cohomology (S) 1) := hcard.1
  let invζ := (brauerInv K Ω).comp (cohomologyMap (rζ) 2).hom.toAddMonoidHom
  have hUU : (Cup) (cohomologyπ (S) 1 (u)) (cohomologyπ (S) 1 (u)) = 0 := by
    have h := congrArg invζ (seedUnramifiedScalarCocycle_square_two (K := K) (Ω := Ω))
    rw [map_zero] at h
    exact h
  exact markedFixedFrobeniusCup_on_inertia433 2 (ζ) (hζ) (hfix) (by decide) μ C hnC hC eval hEval
    hcard.2 φ₀ τ t (u) η huφ₀ huτ htφ htτ hUU hUT

#print axioms markedFixedFrobeniusCup_dyadic_at_prescribed_marks433

end LiftingAudit
