module

public import NewProof.FiniteProperty
public import NewProof.LocalChebotarev
public import NewProof.TemporaryClassArithmetic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Proposition 9.4 without any prescribed auxiliary matrices or
assumptions about attainable norms beyond equation (8.1) itself. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open NewProof.Selmer.Number LiftingAudit LiftingCharZero.PadicFixedDeterminant
open NumberField NewProof.Bootstrap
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

variable [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [IsTopologicalRing R] [T2Space R] [CharZero R]
    [Algebra ℤ_[p] R]

variable [Module (ZMod p) (R ⧸ maximalIdeal R)] {B : Parameters R π p r h}

theorem anchored_uniform (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E]
    (pres : M.Presentations p) (hwild : ∀ v h j, (pres v h j).W.Normal)
    (lo : Temporary.LowData M Ω p)
    (hn : 2 ≤ n) (card : n^2 < Nat.card κ)
    (win : Tower.Window p (⟨0,by omega⟩ : Fin n) π h) (hp : Irreducible π) (hi : IsAdic 𝔪)
    (a : Anchored M B ρ) : ∃ χ, Uniform u l p M π ρ χ := by
  obtain ⟨ha,Sa,S₀,δ,P₀,mark,req,fd,⟨Z⟩⟩ := a
  let : Fintype κ := Fintype.ofFinite _
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let : ∀ n, Finite (trunc 𝔪 n) := fun n => finite_quotient_iff.mpr ⟨n,le_rfl⟩
  obtain ⟨iv,ar⟩ := lo Sa req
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
  obtain ⟨plus,minus,a₀,sign,bound,all⟩ :=
    approximation (d:=δ.range.subtype) (δ:=δ.rangeRestrict) Z E pres hwild req
      M.chebotarev ar win hp hi dist Subtype.val_injective (norm_restrict q) hw size ht
  refine ⟨a₀,bound,h,fun N hN => ?_⟩
  obtain ⟨S,P,_,_,A⟩ := all N hN ∅
  exact at_height u l (by simpa only [Fintype.card_fin] using sign) A

#print axioms anchored_uniform
end NewProof.Number
end
