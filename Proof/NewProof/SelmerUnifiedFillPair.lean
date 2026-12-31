module

public import NewProof.SelmerUnifiedFill
public import NewProof.SelmerUnifiedLocalization
public import NewProof.SelmerUnifiedDual
public import NewProof.SelmerUnifiedCyclotomic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# A primitive of the ordinary compact cup in circle coordinates

The p-adic representative and the finite scalar character induce
the same action on the embedded ℤ/p^j.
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

theorem circle_fill (z : Z) (y : (D₀).cycles) {b : Q → Q → A}
    (hb : IsLocallyConstant (Function.uncurry b))
    (db : ∀ g h k, (χ (σ g)).val * b h k - b (g*h) k + b g (h*k) - b g h =
        transform ρ χ (σ (g*h)) (y.val k) (((H).normalization lc z).val.1 (g,h))) :
    Filling u l L (H).place_continuous T₀ D₀ (continuousAction ρ lc) E₀
      ((H).normalization lc z) y (fun g h => embed (p^j) (b g h)) := by
  refine ⟨hb.comp (embed (p^j)),fun _ _ => embed_zero _,?_⟩
  intro g h k
  change cycloRep j (quotientCyclo u l req g) • embed (p^j) (b h k) -
      embed (p^j) (b (g*h) k) + embed (p^j) (b g (h*k)) - embed (p^j) (b g h) =
    embed (p^j) (transform ρ χ (σ (g*h)) (y.val k) (((H).normalization lc z).val.1 (g,h)))
  rw [← embed_twist,← eq,← map_sub,← map_add,← map_sub,db]

#print axioms circle_fill
end NewProof.Selmer.Unified
