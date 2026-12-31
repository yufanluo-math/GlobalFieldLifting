module

public import NewProof.SelmerUnifiedFillPair
public import NewProof.SelmerUnifiedBranchRoot

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Local terms of the compact trace

The localization of the descended primitive is added to the local
cup. Converting a scalar to its actual root and then using the
branch is the same as evaluating the common local Brauer expression.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NumberField NewProof.Local NewProof.Selmer.Number Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S : Finset (Place K)}

open scoped Classical
variable (O : Orientation K)
local notation "X" => O.sites Ω

open NewProof.Temporary.PT NewProof.Temporary.PT.ByInertia NewProof.Moving.Number
variable (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
  (ν : BrauerInvariant K) {I : Type} [Fintype I] (t : I → Branch K Ω)
local notation "Y" => places u l
local notation "U" => Inertia.places (O.sites Ω) t
local notation "Q" => Places.group (places u l) (Inertia.places (O.sites Ω) t)
local notation "π" => Places.proj (places u l) (Inertia.places (O.sites Ω) t)
local notation "H" => number_quotient O u l (Inertia.places (O.sites Ω) t)
local notation "L" => placeMap (O.sites Ω) t (Places.proj (places u l) (Inertia.places (O.sites Ω) t))

variable (dt : (O.sites Ω).Distinct t) (req : ContainsRequired p (Inertia.places (O.sites Ω) t))
  {Γ M : Type} [Group Γ] {j : ℕ} [AddCommGroup M] [Module (ZMod (p^j)) M] [Finite M]
  [TopologicalSpace M] [DiscreteTopology M]
  {σ : (places u l).group (Inertia.places (O.sites Ω) t) →* Γ}
  (ρ : Γ →* (M ≃ₗ[ZMod (p^j)] M)) (χ : Γ →* (ZMod (p^j))ˣ) (lc : IsLocallyConstant σ)
  (eq : ∀ g, (χ (σ g)).val = PadicInt.toZModPow j (quotientCyclo u l req g).val)
  {ζ : Ω} (hz : IsPrimitiveRoot ζ (p^j))
local instance : IsTopologicalAddGroup M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul (ZMod (p^j)) M := ⟨fun _ => continuous_of_discreteTopology⟩
local notation "A" => ZMod (p^j)
local notation "ω" => MonoidHom.comp χ (MonoidHom.comp σ
  (Places.proj (places u l) (Inertia.places (O.sites Ω) t)))
local notation "T₀" => primal ρ lc
local notation "D₀" => cartier σ ρ χ lc
local notation "E₀" => twistedDual ρ χ lc (quotientCyclo u l req) eq
local notation "P₀" => branches O u l t dt
local notation "Z" => ordinaryZ (number_quotient O u l (Inertia.places (O.sites Ω) t)) ρ lc
variable (act : ActsOnRoots (χ.comp (σ.comp ((places u l).proj (Inertia.places (O.sites Ω) t)))))

theorem local_value (z : Z) (y : (D₀).cycles) {a : Gal(Ω/K) → Gal(Ω/K) → A}
    (ha : Fills X U ω (tracedCup H lc z y).val.1 a)
    {b : Q → Q → A} (d : ∀ x y, a x y = b (π x) (π y)) (i : I) :
    localValue u l L (H).place_continuous P₀ T₀ D₀ (continuousAction ρ lc) E₀ hz
      ((H).normalization lc z) y (fun g h => embed (p^j) (b g h)) i =
    (branchRoot O act hz (t i)).toUnits (traceLocal H lc z y a ha i) := by
  funext g h
  let x := branchEquiv O (t i) g
  let w := branchEquiv O (t i) h
  change unitAt (branchEmbedding O (t i)) hz (embed (p^j) (b (π x) (π w)) +
    embed (p^j) (transform ρ χ (σ (π x)) (y.val (π w)) (((H).normalization lc z).val.2 i x))) =
    (roots (hz.map_of_injective (branchEmbedding O (t i)).injective)
      ((traceLocal H lc z y a ha i).val x w)).toMul
  rw [← map_add,unitAt_embed,local_digit H lc z y ha d]

#print axioms local_value
end NewProof.Selmer.Unified
