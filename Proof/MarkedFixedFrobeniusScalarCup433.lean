module

public import SeedMarkedLocalScalarEvaluation
public import SeedCupCoefficientNaturality

@[expose] public section


/-! A fixed primal vector suffices for the unramified Frobenius cup
test. The other coefficient representation can have ramified action. -/

noncomputable section

namespace LiftingAudit

open CategoryTheory MonoidalCategory GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel
open scoped TensorProduct

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option hygiene false

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
  (n : ℕ) [NeZero n] (ζ : Ωˣ) (hζ : ζ ^ n = 1)
  (hfix : ∀ g : Gal(Ω / K), g (ζ : Ω) = (ζ : Ω))

local notation "G" => Gal(Ω / K)
local notation "S" => zmodRep.{0} G n
local notation "Z" => galUnits.{0} K Ω
local notation "rζ" => markedRootRepHom (K := K) n ζ hζ hfix
local notation "Cup" => markedLocalBrauerPairing n ζ hζ hfix
local notation "h₁" => (show 1 + 1 = 2 from rfl)

theorem markedLocalBrauerPairing_unramifiedLeft433
    [Finite (cohomology (S) 1)] (hcard : Nat.card (cohomology (S) 1) = Nat.card (S) * Nat.card (S))
    (φ₀ τ : G) (t u w : cocycles (S) 1)
    (huφ : zmodCocycleHom u φ₀ = 1) (huτ : zmodCocycleHom u τ = 0)
    (htφ : zmodCocycleHom t φ₀ = 0) (htτ : zmodCocycleHom t τ = 1)
    (hUU : Cup (cohomologyπ (S) 1 u) (cohomologyπ (S) 1 u) = 0)
    (hUT : Cup (cohomologyπ (S) 1 u) (cohomologyπ (S) 1 t) = zmodToQZ n 1) :
    Cup (cohomologyπ (S) 1 u) (cohomologyπ (S) 1 w) = zmodToQZ n (zmodCocycleHom w τ) := by
  rw [seedMarkedScalar_decomposition hcard φ₀ τ u t w huφ huτ htφ htτ, map_add,
    map_zsmul, map_zsmul, hUU, hUT, zsmul_zero, zero_add, ← map_zsmul,
    zsmul_eq_mul, mul_one, ZMod.intCast_zmod_cast]

theorem markedFixedVectorCup_scalarize433
    {A B : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep A] [IsDiscreteRep B]
    (hn : n ≠ 1) (μ : A ⊗ B ⟶ Z) (C : A) (hnC : n • C = 0) (hC : ∀ g : G, A.ρ g C = C)
    (eval : B ⟶ (S)) (hEval : ∀ b : B, μ.hom (C ⊗ₜ[ULift.{0} ℤ] b) = (rζ).hom (eval.hom b))
    (u : cohomology (S) 1) (η : cohomology B 1) :
    brauerInv K Ω (cupPairing μ h₁ (cohomologyMap (seedScalarCoefficientHom n C hnC hC) 1 u) η) =
      Cup u (cohomologyMap eval 1 η) := by
  let f := seedScalarCoefficientHom n C hnC hC
  let mult := zmodMulPairing n (S) (nsmul_zmodRep_eq_zero G n)
  let L := (f ⊗ₘ 𝟙 B) ≫ μ
  let R := (𝟙 (S) ⊗ₘ eval) ≫ mult ≫ (rζ)
  have hBase (b : B) : L.hom ((ULift.up 1 : S) ⊗ₜ[ULift.{0} ℤ] b) =
      R.hom ((ULift.up 1 : S) ⊗ₜ[ULift.{0} ℤ] b) := by
    change μ.hom (f.hom (ULift.up 1) ⊗ₜ[ULift.{0} ℤ] b) =
      (rζ).hom (mult.hom ((ULift.up 1 : S) ⊗ₜ[ULift.{0} ℤ] eval.hom b))
    rw [seedScalarCoefficientHom_one, hEval]
    apply congrArg (rζ).hom
    change eval.hom b = (zmodMulPairing n (S) (nsmul_zmodRep_eq_zero G n)).hom
      ((ULift.up 1 : S) ⊗ₜ[ULift.{0} ℤ] eval.hom b)
    rw [zmodMulPairing_tmul, ZMod.cast_eq_val, ZMod.val_one'' hn, Nat.cast_one, one_zsmul]
  have hPair : L = R := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.ext'
    intro a b
    change L.hom.toLinearMap (a ⊗ₜ[ULift.{0} ℤ] b) = R.hom.toLinearMap (a ⊗ₜ[ULift.{0} ℤ] b)
    rw [seedScalar_eq_smul_one n a, ← TensorProduct.smul_tmul', L.hom.toLinearMap.map_smul,
      R.hom.toLinearMap.map_smul]
    exact congrArg _ (hBase b)
  have hLeft := cupPairing_cohomologyMap μ f (𝟙 B) h₁ u η
  rw [cohomologyMap_id, ModuleCat.id_apply] at hLeft
  change cupPairing μ h₁ (cohomologyMap f 1 u) η = cupPairing L h₁ u η at hLeft
  change brauerInv K Ω (cupPairing μ h₁ (cohomologyMap f 1 u) η) = _
  rw [hLeft, hPair, markedLocalBrauerPairing_apply, markedScalarCup, cohomologyMap_cupPairing]
  have hRight := cupPairing_cohomologyMap (mult ≫ (rζ)) (𝟙 (S)) eval h₁ u η
  rw [cohomologyMap_id, ModuleCat.id_apply] at hRight
  change cupPairing (mult ≫ (rζ)) h₁ u (cohomologyMap eval 1 η) = cupPairing R h₁ u η at hRight
  exact congrArg (brauerInv K Ω) hRight.symm

theorem markedFixedFrobeniusCup_on_inertia433
    {A B : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep A] [IsDiscreteRep B]
    (hn : n ≠ 1) (μ : A ⊗ B ⟶ Z) (C : A) (hnC : n • C = 0) (hC : ∀ g : G, A.ρ g C = C)
    (eval : B ⟶ (S)) (hEval : ∀ b : B, μ.hom (C ⊗ₜ[ULift.{0} ℤ] b) = (rζ).hom (eval.hom b))
    [Finite (cohomology (S) 1)] (hcard : Nat.card (cohomology (S) 1) = Nat.card (S) * Nat.card (S))
    (φ₀ τ : G) (t u : cocycles (S) 1) (η : cocycles B 1)
    (huφ : zmodCocycleHom u φ₀ = 1) (huτ : zmodCocycleHom u τ = 0)
    (htφ : zmodCocycleHom t φ₀ = 0) (htτ : zmodCocycleHom t τ = 1)
    (hUU : Cup (cohomologyπ (S) 1 u) (cohomologyπ (S) 1 u) = 0)
    (hUT : Cup (cohomologyπ (S) 1 u) (cohomologyπ (S) 1 t) = zmodToQZ n 1) :
    brauerInv K Ω (cupPairing μ h₁
        (cohomologyMap (seedScalarCoefficientHom n C hnC hC) 1 (cohomologyπ (S) 1 u))
        (cohomologyπ B 1 η)) =
      zmodToQZ n (eval.hom (degreeOneCocycleValue B η τ)).down := by
  rw [markedFixedVectorCup_scalarize433 n ζ hζ hfix hn μ C hnC hC eval hEval,
    cohomologyMap_cohomologyπ, markedLocalBrauerPairing_unramifiedLeft433 n ζ hζ hfix
      hcard φ₀ τ t u (HomologicalComplex.cyclesMap (cochainsMap eval) 1 η) huφ huτ htφ htτ hUU hUT]
  apply congrArg (zmodToQZ n)
  change (cochainOf (S) (cocycleι (S) 1 (HomologicalComplex.cyclesMap (cochainsMap eval) 1 η)) ![τ]).down = _
  rw [cochainOf_cocycleι_cyclesMap]

#print axioms markedLocalBrauerPairing_unramifiedLeft433
#print axioms markedFixedVectorCup_scalarize433
#print axioms markedFixedFrobeniusCup_on_inertia433

end LiftingAudit
