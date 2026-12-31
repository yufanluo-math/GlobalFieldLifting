module

public import SeedMarkedKummerCup
public import SeedLocalScalarPairingFormula
public import MarkedCharacterCupSkew

@[expose] public section


/-! The signed two-coordinate formula for the native scalar cup,
with values in the local Brauer invariant and the marked root of unity. -/

noncomputable section

namespace LiftingAudit

open CategoryTheory MonoidalCategory GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 2200000
set_option quotPrecheck false
set_option hygiene false

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
  (n : ℕ) [NeZero n] (ζ : Ωˣ) (hζ : ζ ^ n = 1)
  (hfix : ∀ g : Gal(Ω / K), g (ζ : Ω) = (ζ : Ω))

local notation "A" => zmodRep.{0} Gal(Ω / K) n
local notation "W" => cohomology (A) 1
local notation "mapζ" => cohomologyMap (markedRootRepHom (K := K) n ζ hζ hfix) 2
local notation "invζ" => (brauerInv K Ω).comp (mapζ).hom.toAddMonoidHom

def markedLocalBrauerPairing : (W) →+ (W) →+ QZ where
  toFun x := (invζ).comp (bilinAddHom (markedScalarCup n) x)
  map_zero' := by ext y; simp
  map_add' x y := by ext z; simp

theorem markedLocalBrauerPairing_apply (x y : W) :
    markedLocalBrauerPairing n ζ hζ hfix x y = brauerInv K Ω (mapζ (markedScalarCup n x y)) :=
  rfl

theorem markedLocalBrauerPairing_formula (t u : cocycles (A) 1)
    (y : Ωˣ) (a : Kˣ) (ha : ord (a : K) = 1) (hy : (y : Ω) ^ n = algebraMap K Ω a)
    (ht : ∀ g : Gal(Ω / K), g (y : Ω) = (ζ : Ω) ^ (zmodCocycleHom t g).val * y)
    (hu : ∀ g : Gal(Ω / K), unramifiedDegree K Ω g = Multiplicative.ofAdd 1 → zmodCocycleHom u g = 1)
    (htt : markedScalarCup n (cohomologyπ _ 1 t) (cohomologyπ _ 1 t) = 0)
    (huu : markedScalarCup n (cohomologyπ _ 1 u) (cohomologyπ _ 1 u) = 0)
    (a₁ a₂ b₁ b₂ : ZMod n) :
    markedLocalBrauerPairing n ζ hζ hfix
      ((ZMod.cast a₁ : ℤ) • cohomologyπ _ 1 u + (ZMod.cast a₂ : ℤ) • cohomologyπ _ 1 t)
      ((ZMod.cast b₁ : ℤ) • cohomologyπ _ 1 u + (ZMod.cast b₂ : ℤ) • cohomologyπ _ 1 t) =
      zmodToQZ n (a₁ * b₂ - a₂ * b₁) := by
  let cup := markedLocalBrauerPairing n ζ hζ hfix
  let f : W := cohomologyπ _ 1 u
  let i : W := cohomologyπ _ 1 t
  have iF : cup i f = -zmodToQZ n 1 :=
    markedScalarCup_localKummer_invariant n ζ hζ hfix y a ha hy t u ht hu
  have hs := congrArg (invζ) (markedCharacter_cup_skew n f i)
  change (invζ) (markedScalarCup n f i + markedScalarCup n i f) = (invζ) 0 at hs
  rw [map_add, map_zero] at hs
  change cup f i + cup i f = 0 at hs
  rw [iF, ← sub_eq_add_neg, sub_eq_zero] at hs
  exact seedLocalScalarPairing_formula n cup f i
    (by change (invζ) (markedScalarCup n f f) = 0; rw [huu, map_zero])
    (by change (invζ) (markedScalarCup n i i) = 0; rw [htt, map_zero])
    hs iF a₁ a₂ b₁ b₂

#print axioms markedLocalBrauerPairing_apply
#print axioms markedLocalBrauerPairing_formula

end LiftingAudit
