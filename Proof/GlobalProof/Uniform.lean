module

public import GlobalProof.Approx
public import GlobalProof.Start
public import NewProof.FiniteUniform

@[expose] public section


/-!
# Uniformity with one determinant and one coefficient ring
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open scoped Padic
open NewProof.Number (Norm norm_restrict norm_extend)
open IsDiscreteValuationRing (addVal)
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000

variable {p n e s w h r N : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [TopologicalSpace R]
    {M : Frame K} {π : R} {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) (ResidueField R)}
    {χ : Gal(AlgebraicClosure K/K) →* Rˣ} {Q : ℤ_[p]ˣ} {S : Finset (FinPrime K)}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "X₀" => M.sites

open LiftingAudit LiftingCharZero.PadicFixedDeterminant NewProof.Bootstrap

def AtHeight (p : ℕ) [Fact p.Prime] (M : Frame K) (π : R) (ρ : Γ →* GL (Fin n) κ)
    (χ : Γ →* Rˣ) (w a₀ N : ℕ) : Prop :=
  ∃ (S : Finset (FinPrime K)) (P : Γ →* GL (Fin n) (trunc 𝔪 N)),
    Approximation p M π ρ χ.range.subtype χ.rangeRestrict w a₀ S P

structure Uniform (p : ℕ) [Fact p.Prime] (M : Frame K) (π : R)
    (ρ : Γ →* GL (Fin n) κ) (χ : Γ →* Rˣ) : Prop where
  residual : IsLocallyConstant ρ
  continuous : IsLocallyConstant χ
  finite : Finite χ.range
  det : ∀ g, Units.map (residue R).toMonoidHom (χ g) = GeneralLinearGroup.det (ρ g)
  approximations : ∀ w : ℕ, 1 ≤ w → ∀ s e : ℕ, ∀ Q : ℤ_[p]ˣ, e ∣ s →
    Norm ρ χ Q s e → w + e ≤ s →
    ∃ a₀, max w (AuxTame.depth s w) ≤ a₀ ∧ ∃ N₀, ∀ N ≥ N₀, AtHeight p M π ρ χ w a₀ N

variable [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [IsTopologicalRing R] [T2Space R] [CharZero R]
    [Algebra ℤ_[p] R]

variable [Module (ZMod p) (R ⧸ maximalIdeal R)] {B : Parameters R π p r h}

theorem anchored_uniform (c : Cross K p) {tr : Transitive K}
    (C : FrobeniusClasses K) (du : DualityInput M tr p)
    (hn : 2 ≤ n) (card : n^2 < Nat.card κ)
    (win : Tower.Window p (⟨0,by omega⟩ : Fin n) π h) (hp : Irreducible π) (hi : IsAdic 𝔪)
    (a : Anchored M B ρ) : ∃ χ, Uniform p M π ρ χ := by
  obtain ⟨ha,Sa,S₀,δ,P₀,mark,req,fd,⟨Z⟩⟩ := a
  let : Fintype κ := Fintype.ofFinite _
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let : ∀ n, Finite (trunc 𝔪 n) := fun n => finite_quotient_iff.mpr ⟨n,le_rfl⟩
  obtain ⟨iv,ar⟩ := du.low c req
  rw [Nat.card_eq_fintype_card] at card
  refine ⟨δ,ha,Z.ct,fd,?_,?_⟩
  · intro g
    refine Eq.trans ?_ (congrArg GeneralLinearGroup.det (Z.res g))
    refine Eq.trans ?_ (GeneralLinearGroup.map_det (res 𝔪 B.pos) (P₀ g)).symm
    exact congrArg (Units.map (res 𝔪 B.pos).toMonoidHom) (Z.det g).symm
  intro w hw s e Q div q size
  have val : addVal R (algebraMap ℤ_[p] R (p : ℤ_[p])) = e := by rw [map_natCast,q.ram]
  obtain ⟨t,ht⟩ := matrices_exist (regular_frobenius hn card
    (algebraMap ℤ_[p] R) q.pos val hp q.size div)
  rw [← q.base] at ht
  have dist : (⟨0,by omega⟩:Fin n) ≠ ⟨1,by omega⟩ := by simp
  obtain ⟨a₀,bound,all⟩ :=
    approximation (d:=δ.range.subtype) (δ:=δ.rangeRestrict) Z c tr req
      (M.chebotarev C) ar win hp hi dist Subtype.val_injective (norm_restrict q) hw size ht
  refine ⟨a₀,bound,h,fun N hN => ?_⟩
  obtain ⟨S,P,_,_,A⟩ := all N hN ∅
  exact ⟨S,P,A⟩

#print axioms anchored_uniform
end GlobalProof.FF
end
