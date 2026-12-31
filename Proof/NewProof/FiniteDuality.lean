module

public import NewProof.SelmerNumberQuotient
public import NewProof.SelmerNumberPrecision

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Number-field duality input for any admissible support. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open NewProof.Selmer.Number
open NumberField
open IsDiscreteValuationRing (addVal)
open scoped Padic Classical
set_option maxRecDepth 8500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 165000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p n e s w h r N : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [TopologicalSpace R]
    {M : Orientation K} {π : R} {ρ : Gal(Ω/K) →* GL (Fin n) (ResidueField R)}
    {χ : Gal(Ω/K) →* Rˣ} {Q : ℤ_[p]ˣ} {S : Finset (Local.Place K)}
    (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "Γ" => Gal(Ω/K)
local notation "X₀" => M.sites Ω
local notation "Y₀" => places u l


def Duality (p : ℕ) [Fact p.Prime] (π : R) : Prop :=
  ∀ S : Finset (Local.Place K), ContainsRequired p S →
    Nonempty (Selmer.Standard.Laws (places u l) S (cyclotomic K Ω p) π)

end NewProof.Number
end
