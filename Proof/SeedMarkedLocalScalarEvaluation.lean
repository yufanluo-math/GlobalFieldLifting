module

public import SeedMarkedLocalBrauerPairing
public import TrivialDegreeOneCoordinates

@[expose] public section


/-! The signed local Brauer pairing reads the Frobenius and inertia
values of arbitrary scalar cocycles in the actual inhomogeneous model. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option hygiene false

section Evaluation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : ℕ} [NeZero n]

local notation "A" => zmodRep.{0} G n

omit [NeZero n] in
theorem seedMarkedScalar_decomposition
    [Finite (cohomology (A) 1)] (hcard : Nat.card (cohomology (A) 1) = Nat.card (A) * Nat.card (A))
    (φ τ : G) (u t z : cocycles (A) 1)
    (huφ : zmodCocycleHom u φ = 1) (huτ : zmodCocycleHom u τ = 0)
    (htφ : zmodCocycleHom t φ = 0) (htτ : zmodCocycleHom t τ = 1) :
    cohomologyπ (A) 1 z =
      (ZMod.cast (zmodCocycleHom z φ) : ℤ) • cohomologyπ (A) 1 u +
      (ZMod.cast (zmodCocycleHom z τ) : ℤ) • cohomologyπ (A) 1 t := by
  let : Module (ZMod n) (A) := AddCommGroup.zmodModule (nsmul_zmodRep_eq_zero G n)
  let htriv : ∀ g (a : A), (A).ρ g a = a := fun _ _ => rfl
  let e := trivialDegreeOnePairEquiv (A) htriv φ τ (zmodCocycleHom u) (zmodCocycleHom t)
    (isLocallyConstant_zmodCocycleHom u) (isLocallyConstant_zmodCocycleHom t)
    (zmodCocycleHom_mul u) (zmodCocycleHom_mul t) huφ huτ htφ htτ hcard
  have hm (g : G) (c : cocycles (A) 1) :
      (trivialDegreeOneEvaluate (A) htriv g (cohomologyπ (A) 1 c)).down =
        zmodCocycleHom c g :=
    congrArg ULift.down (trivialDegreeOneEvaluate_mk (A) htriv g c)
  apply e.injective
  change ((trivialDegreeOneEvaluate (A) htriv φ).prod (trivialDegreeOneEvaluate (A) htriv τ)) _ =
    ((trivialDegreeOneEvaluate (A) htriv φ).prod (trivialDegreeOneEvaluate (A) htriv τ)) _
  apply Prod.ext
  · apply ULift.ext
    change (trivialDegreeOneEvaluate (A) htriv φ (cohomologyπ (A) 1 z)).down = _
    rw [hm]
    change zmodCocycleHom z φ = (trivialDegreeOneEvaluate (A) htriv φ
      ((ZMod.cast (zmodCocycleHom z φ) : ℤ) • cohomologyπ (A) 1 u +
       (ZMod.cast (zmodCocycleHom z τ) : ℤ) • cohomologyπ (A) 1 t)).down
    rw [map_add, map_zsmul, map_zsmul]
    change zmodCocycleHom z φ =
      (ZMod.cast (zmodCocycleHom z φ) : ℤ) • (trivialDegreeOneEvaluate (A) htriv φ (cohomologyπ (A) 1 u)).down +
      (ZMod.cast (zmodCocycleHom z τ) : ℤ) • (trivialDegreeOneEvaluate (A) htriv φ (cohomologyπ (A) 1 t)).down
    rw [hm, hm, huφ, htφ, smul_zero, add_zero, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_cast]
  · apply ULift.ext
    change (trivialDegreeOneEvaluate (A) htriv τ (cohomologyπ (A) 1 z)).down = _
    rw [hm]
    change zmodCocycleHom z τ = (trivialDegreeOneEvaluate (A) htriv τ
      ((ZMod.cast (zmodCocycleHom z φ) : ℤ) • cohomologyπ (A) 1 u +
       (ZMod.cast (zmodCocycleHom z τ) : ℤ) • cohomologyπ (A) 1 t)).down
    rw [map_add, map_zsmul, map_zsmul]
    change zmodCocycleHom z τ =
      (ZMod.cast (zmodCocycleHom z φ) : ℤ) • (trivialDegreeOneEvaluate (A) htriv τ (cohomologyπ (A) 1 u)).down +
      (ZMod.cast (zmodCocycleHom z τ) : ℤ) • (trivialDegreeOneEvaluate (A) htriv τ (cohomologyπ (A) 1 t)).down
    rw [hm, hm, huτ, htτ, smul_zero, zero_add, zsmul_eq_mul, mul_one, ZMod.intCast_zmod_cast]

end Evaluation

section Local

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
  (n : ℕ) [NeZero n] (ζ : Ωˣ) (hζ : ζ ^ n = 1)
  (hfix : ∀ g : Gal(Ω / K), g (ζ : Ω) = (ζ : Ω))

local notation "A" => zmodRep.{0} Gal(Ω / K) n

theorem markedLocalBrauerPairing_on_cocycle_values
    [Finite (cohomology (A) 1)] (hcard : Nat.card (cohomology (A) 1) = Nat.card (A) * Nat.card (A))
    (φ τ : Gal(Ω / K)) (t u z w : cocycles (A) 1)
    (huφ : zmodCocycleHom u φ = 1) (huτ : zmodCocycleHom u τ = 0)
    (htφ : zmodCocycleHom t φ = 0) (htτ : zmodCocycleHom t τ = 1)
    (y : Ωˣ) (a : Kˣ) (ha : ord (a : K) = 1) (hy : (y : Ω) ^ n = algebraMap K Ω a)
    (ht : ∀ g : Gal(Ω / K), g (y : Ω) = (ζ : Ω) ^ (zmodCocycleHom t g).val * y)
    (hu : ∀ g : Gal(Ω / K), unramifiedDegree K Ω g = Multiplicative.ofAdd 1 → zmodCocycleHom u g = 1)
    (htt : markedScalarCup n (cohomologyπ _ 1 t) (cohomologyπ _ 1 t) = 0)
    (huu : markedScalarCup n (cohomologyπ _ 1 u) (cohomologyπ _ 1 u) = 0) :
    markedLocalBrauerPairing n ζ hζ hfix (cohomologyπ (A) 1 z) (cohomologyπ (A) 1 w) =
      zmodToQZ n (zmodCocycleHom z φ * zmodCocycleHom w τ - zmodCocycleHom z τ * zmodCocycleHom w φ) := by
  rw [seedMarkedScalar_decomposition hcard φ τ u t z huφ huτ htφ htτ,
    seedMarkedScalar_decomposition hcard φ τ u t w huφ huτ htφ htτ]
  exact markedLocalBrauerPairing_formula n ζ hζ hfix t u y a ha hy ht hu htt huu _ _ _ _

end Local

#print axioms seedMarkedScalar_decomposition
#print axioms markedLocalBrauerPairing_on_cocycle_values

end LiftingAudit
