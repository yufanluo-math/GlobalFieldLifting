module

public import NewProof.SelmerSeedBridge
public import NewProof.SelmerPlaces
public import NewProof.LocalCyclotomic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The marked seed on a number field

The determinant and the cyclotomic character in the fixed seed
are the actual characters on the original absolute Galois group.
The local groups are those of the completions.
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField IsDedekindDomain GroundTheory.ProfCoh NewProof.Local
set_option maxRecDepth 8000
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 55000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
open Matrix LiftingAudit IsLocalRing
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [TopologicalSpace D]
  {δ : D →* Rˣ} {π : R} {i c : n}
variable (j : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
  (M : Orientation K)
local notation "𝔪" => maximalIdeal R

variable (S₀ : Finset (Place K)) (kind : Place K → PlaceKind) (a₀ : ℕ)
  (ρ : Gal(Ω/K) →* GL n (ResidueField R)) (d : Gal(Ω/K) →* D)
  (A : Triples.Setup δ (ρ.prod (d.prod (cyclotomic K Ω p))).range π i c)
  (P : Gal(Ω/K) →* GL n (Graded.trunc (maximalIdeal R) A.N))

theorem number_seed (req : ContainsRequired p S₀)
    (δinj : Function.Injective δ) (lc : IsLocallyConstant P) (hd : Continuous d)
    (res : ∀ g, GeneralLinearGroup.map (Graded.res 𝔪 A.positive) (P g) = ρ g)
    (det : ∀ g, GeneralLinearGroup.det (P g) =
      Units.map (Graded.proj 𝔪 A.N).toMonoidHom (δ (d g)))
    (full : (Graded.joint ρ (δ.comp d) (cyclotomic K Ω p)).map P =
      Graded.gamma (Graded.layerIdeal 𝔪 A.N) 1)
    (sp : (M.sites Ω).Supported S₀ P) (sd : (M.sites Ω).Supported S₀ d)
    (charts : ∀ v ∈ S₀, ∃ b, (M.sites Ω).prime b = v ∧
      ∃ U : (M.sites Ω).decomp b →* GL n R,
        Mixed.LocalLift ((M.sites Ω).decomp b) P (δ.comp d) U ∧ ∃ a ≤ a₀,
        Nonempty (Local.Family π (2*A.W-1) a ((kind v).rank (Fintype.card n ^ 2 - 1)) U)) :
    ∃ F : A.FixedSeed (places j l) S₀, F.residual = ρ ∧ F.data.seed.d = d ∧
      F.data.seed.u = cyclotomic K Ω p ∧ ∀ v ∈ S₀, Nonempty (F.Chart kind a₀ v) := by
  exact Triples.Setup.seed_bridge A (M.sites Ω) (places j l) S₀ kind a₀ ρ d (cyclotomic K Ω p) rfl δinj P lc hd
    (cyclotomicCharacter.continuous p K Ω) res det full sp sd (M.cyclotomic_supported req)
    (outside j l M S₀) (maps j l M) charts

#print axioms number_seed
end NewProof.Selmer.Number
