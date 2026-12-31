module

public import MarkedToralBottomEvaluation433

@[expose] public section


/-! The local Tate invariant for the unramified change of the marked
Frobenius on the original square. Its value on every injected residual
dual cohomology class vanishes. -/
noncomputable section
namespace LiftingAudit
open CategoryTheory MonoidalCategory GroundTheory.ProfCoh GroundTheory.LocalField
  ValuativeRel Matrix TruncatedPolynomialCube433
open scoped TensorProduct
attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option hygiene false

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
  (n : ℕ+) [Fact (n : ℕ).Prime]
  (e : Additive (rootsOfUnity (n : ℕ) Ω) ≃+ ZMod n)
  (hnorm : (n : ℕ) ∣ Nat.card 𝓀[K] - 1)
local notation "G" => Gal(Ω / K)
local notation "S" => zmodRep.{0} G n
local notation "ζ" => seedMarkedRoot n e
local notation "rζ" => markedRootRepHom (K := K) n (ζ) (seedMarkedRoot_pow n e) (seedMarkedRoot_fixed n e hnorm)
local notation "u" => seedUnramifiedScalarCocycle (K := K) (Ω := Ω) n

variable {k I : Type} [Field k] [Fintype k] [Fintype I] [DecidableEq I] [CharP k n]
  (r : G →* GL I (Square k)) [Fact (IsLocallyConstant r)]
  (hs : ∀ g : G, squareMatrixResidual433 k I (r g) = 1)
local notation "E" => nativeSquareTraceZeroRep433 r
local notation "M" => nativeSquareResidualRep433 r
local notation "D" => nativeSquareTwistedAdjointRep433 n (1 : G →* (ZMod n)ˣ) r
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "t" C:arg => (nativeSquareTraceZeroIncl433 r).hom C
local notation "π₀" => nativeSquareTraceZeroProj433 r
local instance : IsDiscreteRep E := nativeSquareTraceZeroRep_isDiscrete433 r Fact.out
local instance : IsDiscreteRep (dualRep S E) := nativeSquareTraceZeroDual_isDiscrete433 S r Fact.out
local instance : IsDiscreteRep (dualRep S M) := nativeSquareResidualDual_isDiscrete433 S r Fact.out

abbrev markedToralLocalInvariant433 (C : sl) (η : cohomology (dualRep (S) (E)) 1) :=
  brauerInv K Ω (cupPairing (evalPairing (S) (E) ≫ rζ) (show 1+1=2 from rfl)
    (cohomologyMap (seedScalarCoefficientHom (n : ℕ) (t C) (markedToralBottom_primeTorsion433 n r C)
       (markedToralBottom_fixed433 r hs C)) 1 (cohomologyπ S 1 u)) η)

variable (hunit : IsUnit ((n : ℕ) : 𝒪[K])) (a : 𝒪[K]) (ha : Irreducible a)
  (γ : Ωˣ) (hγ : (γ : Ω) ^ (n : ℕ) = algebraMap K Ω (a : K))
  (φ τ : G) (hφ : unramifiedDegree K Ω φ = Multiplicative.ofAdd 1)
  (hτ : τ ∈ inertiaGroup K Ω) (hMark : τ (γ : Ω) = ((ζ : Ωˣ) : Ω) * γ)
local notation "inv" => markedToralLocalInvariant433 n e hnorm r hs
include hunit ha hγ hφ hτ hMark in
theorem markedToral_localInvariant_value433 (C : sl) (η : cocycles (dualRep S E) 1) :
    inv C (cohomologyπ (dualRep S E) 1 η) =
      zmodToQZ n ((degreeOneCocycleValue (dualRep S E) η τ : E →ₗ[ULift.{0} ℤ] S) (t C)).down :=
  (markedFixedFrobeniusCup_prime_at_prescribed_marks433 n e hnorm hunit a ha γ hγ φ τ hφ hτ hMark
    (evalPairing S E ≫ rζ) (t C) (markedToralBottom_primeTorsion433 n r C)
    (markedToralBottom_fixed433 r hs C) (fixedVectorDualEval433 S E (t C) (markedToralBottom_fixed433 r hs C))
    (fixedVectorDualEval_pairing433 S E (t C) (markedToralBottom_fixed433 r hs C) rζ) η).2

include hunit ha hγ hφ hτ hMark in
theorem markedToral_localInvariant_injected433 (C : sl) (κ : cohomology (dualRep S M) 1) :
    inv C ((cohomologyMap (dualMap S π₀) 1).hom κ) = 0 := by
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective (dualRep S M) 1 κ
  rw [cohomologyMap_cohomologyπ,
    markedToral_localInvariant_value433 n e hnorm r hs hunit a ha γ hγ φ τ hφ hτ hMark]
  change zmodToQZ n (((cochainOf (dualRep S E) (cocycleι _ 1
    (HomologicalComplex.cyclesMap (cochainsMap (dualMap S π₀)) 1 z)) ![τ]) (t C)).down) = 0
  rw [cochainOf_cocycleι_cyclesMap]
  change zmodToQZ n (((degreeOneCocycleValue (dualRep S M) z τ : M →ₗ[ULift.{0} ℤ] S)
    ((π₀).hom (t C))).down) = 0
  have hz : (π₀).hom (t C) = 0 := by
    change (squareTraceZeroCoordinateEquiv433 k I (squareTraceZeroInclusion433 k I C)).1 = 0
    rw [squareTraceZeroInclusion_coordinates433]
  rw [hz, map_zero]
  exact map_zero (zmodToQZ n)

local instance : NeZero (n : ℕ) := ⟨(Fact.out : (n : ℕ).Prime).ne_zero⟩
attribute [local instance] ZMod.algebra
local instance : Module (ZMod n) sl := Module.restrictScalars (ZMod n) k sl

include hunit ha hγ hφ hτ hMark in
theorem markedToral_localInvariant_matrix433 [IsDiscreteRep D] (i : I) (C : sl) (η : cocycles D 1) :
    inv C ((cohomologyMap (markedToralDualFunctional433 n i r) 1).hom (cohomologyπ D 1 η)) =
      zmodToQZ n (traceZeroPrimePairing433 n i
        (squareScalarCoordinateEquiv k I (degreeOneCocycleValue D η τ)).1 C) := by
  rw [cohomologyMap_cohomologyπ,
    markedToral_localInvariant_value433 n e hnorm r hs hunit a ha γ hγ φ τ hφ hτ hMark]
  change zmodToQZ n (((cochainOf (dualRep S E) (cocycleι _ 1
    (HomologicalComplex.cyclesMap (cochainsMap (markedToralDualFunctional433 n i r)) 1 η)) ![τ]) (t C)).down) = _
  rw [cochainOf_cocycleι_cyclesMap]
  exact congrArg (zmodToQZ n) (markedToralDualFunctional_bottom433 n i r (degreeOneCocycleValue D η τ) C)

#print axioms markedToral_localInvariant_value433
#print axioms markedToral_localInvariant_injected433
#print axioms markedToral_localInvariant_matrix433
end LiftingAudit
