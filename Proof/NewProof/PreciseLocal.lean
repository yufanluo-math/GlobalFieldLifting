module

public import NewProof.PreciseRank
public import NewProof.BootstrapShape

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

noncomputable section
namespace NewProof.Number
open Matrix IsLocalRing NewProof.Local NewProof.Mixed NewProof.Graded
open NewProof.Selmer.Number NumberField
open scoped Padic Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 8800
set_option synthInstance.maxHeartbeats 125000
set_option Elab.async false
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p n w a t N : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [TopologicalSpace R]
    {M : Orientation K} {π : R} {ρ : Gal(Ω/K) →* GL (Fin n) (ResidueField R)}
    {χ : Gal(Ω/K) →* Rˣ} {S : Finset (Local.Place K)}
    (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "Γ" => Gal(Ω/K)
local notation "X₀" => M.sites Ω
local notation "Y₀" => places u l

/-- The lift has the prescribed determinant at every member, and
the full local correction and rank statements hold at the common depth. -/
def FamiliesAt (p : ℕ) [Fact p.Prime] (π : R) (χ : Γ →* Rˣ)
    (w a : ℕ) (P : Γ →* GL (Fin n) (trunc 𝔪 N)) (v : Local.Place K) : Prop :=
  ∃ (σ : GroupAt v →* GL (Fin n) R) (t : ℕ) (F : Family π w a t σ),
    Continuous σ ∧
    (∀ g, GeneralLinearGroup.map (proj 𝔪 N) (σ g) = P ((Y₀).loc v g)) ∧
    (∀ τ ∈ F.members, (∀ g, GeneralLinearGroup.det (τ g) = χ ((Y₀).loc v g)) ∧
      RankFormula p v τ t)

variable [CharZero R] [IsTopologicalRing R]

theorem Approximation.at_prime {plus minus : InfinitePlace K → ℕ}
    {P : Γ →* GL (Fin n) (trunc 𝔪 N)}
    (A : Approximation p M π ρ (MonoidHom.id Rˣ) χ plus minus w a S P)
    (hπ : Irreducible π) (v : Local.Place K) (hv : v ∈ S) :
    FamiliesAt u l p π χ w a P v := by
  obtain ⟨b,rfl,U,hU,d,hd,⟨F⟩⟩ := A.charts v hv
  rw [Fintype.card_fin] at F
  obtain ⟨g,f,sur,cf,eq⟩ := maps u l M b
  obtain ⟨C,hC⟩ := Bootstrap.Parameters.lift_matrix A.pos (P g)
  let σ := Frame.representation C⁻¹ (U.comp f)
  let B := (((F.atDepth hd).pull f sur cf hπ.ne_zero).conjugate C⁻¹)
  refine ⟨σ,_,B,B.continuous _ B.center,?_,?_⟩
  · intro x
    change GeneralLinearGroup.map (proj 𝔪 N) (C⁻¹ * U (f x) * (C⁻¹)⁻¹) = _
    rw [map_mul,map_mul,inv_inv,map_inv,hC,(hU.1 _).1,eq,map_mul,map_mul,map_inv]
    group
  · intro τ hτ
    refine ⟨?_,?_⟩
    · intro x
      rw [B.det τ hτ x]
      change GeneralLinearGroup.det (C⁻¹ * U (f x) * (C⁻¹)⁻¹) = _
      rw [map_mul,map_mul,map_inv,inv_inv,(hU.1 _).2,MonoidHom.comp_apply,MonoidHom.id_apply,
        eq,map_mul,map_mul,map_inv,mul_comm (χ g),mul_inv_cancel_right,
        mul_comm (GeneralLinearGroup.det C)⁻¹,mul_assoc,inv_mul_cancel,mul_one]
    · exact rank_formula (p := p) hπ plus minus (v := (X₀).prime b) B τ hτ

#print axioms Approximation.at_prime
end NewProof.Number
end
