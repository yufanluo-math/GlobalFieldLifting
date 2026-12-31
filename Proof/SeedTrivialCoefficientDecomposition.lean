module

public import SeedCupCoefficientNaturality

@[expose] public section


/-! At a place where the action is trivial, each native local H¹ class
is a sum of the two marked scalar characters with its actual
Frobenius and inertia values as coefficients. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1550000
set_option quotPrecheck false
set_option hygiene false

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {n : ℕ} [NeZero n]

local notation "S" => zmodRep.{0} G n

theorem seedScalarCoefficient_at_mark {A : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep A]
    (hA : ∀ g (a : A), A.ρ g a = a) (a : A) (hna : n • a = 0)
    (z : cocycles (S) 1) (g : G) :
    trivialDegreeOneEvaluate A hA g
      (cohomologyMap (seedScalarCoefficientHom n a hna (fun s => hA s a)) 1
        (cohomologyπ (S) 1 z)) = (zmodCocycleHom z g).val • a := by
  rw [cohomologyMap_cohomologyπ, trivialDegreeOneEvaluate_mk]
  change cochainOf A (cocycleι A 1 (HomologicalComplex.cyclesMap
      (cochainsMap (seedScalarCoefficientHom n a hna (fun s => hA s a))) 1 z)) ![g] = _
  rw [cochainOf_cocycleι_cyclesMap]
  exact seedScalarCoefficientHom_apply n a hna (fun s => hA s a) (zmodCocycleHom z g)

theorem seedTrivialCoefficient_decomposition
    (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A] [Finite (cohomology A 1)]
    (hn : n ≠ 1) (hA : ∀ g (a : A), A.ρ g a = a) (hAnn : ∀ a : A, n • a = 0)
    (hcard : Nat.card (cohomology A 1) = Nat.card A * Nat.card A)
    (φ τ : G) (u t : cocycles (S) 1) (z : cocycles A 1)
    (huφ : zmodCocycleHom u φ = 1) (huτ : zmodCocycleHom u τ = 0)
    (htφ : zmodCocycleHom t φ = 0) (htτ : zmodCocycleHom t τ = 1) :
    let a := degreeOneCocycleValue A z φ
    let b := degreeOneCocycleValue A z τ
    cohomologyπ A 1 z =
      cohomologyMap (seedScalarCoefficientHom n a (hAnn a) (fun g => hA g a)) 1 (cohomologyπ (S) 1 u) +
      cohomologyMap (seedScalarCoefficientHom n b (hAnn b) (fun g => hA g b)) 1 (cohomologyπ (S) 1 t) := by
  intro a b
  let : Module (ZMod n) A := AddCommGroup.zmodModule hAnn
  let e := trivialDegreeOnePairEquiv A hA φ τ (zmodCocycleHom u) (zmodCocycleHom t)
    (isLocallyConstant_zmodCocycleHom u) (isLocallyConstant_zmodCocycleHom t)
    (zmodCocycleHom_mul u) (zmodCocycleHom_mul t) huφ huτ htφ htτ hcard
  apply e.injective
  change ((trivialDegreeOneEvaluate A hA φ).prod (trivialDegreeOneEvaluate A hA τ)) _ =
    ((trivialDegreeOneEvaluate A hA φ).prod (trivialDegreeOneEvaluate A hA τ)) _
  apply Prod.ext
  · change trivialDegreeOneEvaluate A hA φ (cohomologyπ A 1 z) =
      trivialDegreeOneEvaluate A hA φ (_ + _)
    rw [trivialDegreeOneEvaluate_mk, map_add, seedScalarCoefficient_at_mark hA,
      seedScalarCoefficient_at_mark hA, huφ, htφ, ZMod.val_one'' hn,
      ZMod.val_zero, one_nsmul, zero_nsmul, add_zero]
  · change trivialDegreeOneEvaluate A hA τ (cohomologyπ A 1 z) =
      trivialDegreeOneEvaluate A hA τ (_ + _)
    rw [trivialDegreeOneEvaluate_mk, map_add, seedScalarCoefficient_at_mark hA,
      seedScalarCoefficient_at_mark hA, huτ, htτ, ZMod.val_zero,
      ZMod.val_one'' hn, zero_nsmul, one_nsmul, zero_add]

#print axioms seedScalarCoefficient_at_mark
#print axioms seedTrivialCoefficient_decomposition

end LiftingAudit
