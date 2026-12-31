module

public import GlobalProof.Uniform
public import GlobalProof.OCPrecision
public import GlobalProof.StopCore
public import NewProof.Proposition101

@[expose] public section


/-!
# Proposition 10.1. A single finite set for a continuous integral lift
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix IsLocalRing NewProof.Local NewProof.Tower LiftingAudit LiftingCharZero.PadicFixedDeterminant
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open scoped Padic MatrixGroups
open NewProof.Number (Norm norm_extend)
set_option maxRecDepth 11500
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 230000

variable {p n e s w h r N : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [TopologicalSpace R]
    {M : Frame K} {π : R} {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin n) (ResidueField R)}
    {χ : Gal(AlgebraicClosure K/K) →* Rˣ} {Q : ℤ_[p]ˣ} {S : Finset (FinPrime K)}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "Γ" => Gal(AlgebraicClosure K/K)

/-- A single finite support for the integral lift, with prescribed determinant. -/
def FixedLift (M : Frame K) (ρ : Γ →* GL (Fin n) κ) (χ : Γ →* Rˣ) : Prop :=
  ∃ (S : Finset (FinPrime K)) (U : Γ →* GL (Fin n) R),
    S.Nonempty ∧ Continuous U ∧ M.sites.Supported S U ∧
      (∀ g, GeneralLinearGroup.det (U g) = χ g) ∧
      (∀ g, GeneralLinearGroup.map (residue R) (U g) = ρ g)

variable [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [IsTopologicalRing R] [T2Space R] [CharZero R]
    [Algebra ℤ_[p] R]

omit [CharZero R] [T2Space R] in
theorem stop_uniform (c : Cross K p) (tr : Transitive K) (cheb : FrobeniusClasses K)
    (laws : ∃ inv, FFTheorems (GlobalProof.FF.places K) (cyclotomic K Ω p) R inv)
    (hp : Irreducible π) (U : Uniform p M π ρ χ)
    [TopologicalSpace χ.range] [DiscreteTopology χ.range]
    (cc : Continuous χ.rangeRestrict)
    {i j : Fin n}
    (C : Selmer.Triples.Precision χ.range.subtype
      (ρ.prod (χ.rangeRestrict.prod (cyclotomic K Ω p))).range π i j) :
    FixedLift M ρ χ := by
  let : Finite χ.range := U.finite
  have q : Norm ρ χ.rangeRestrict C.Q₀ C.s C.e :=
    ⟨C.positive,C.ram,(le_max_left _ _).trans C.size,C.base,C.target.norm⟩
  obtain ⟨a₀,depth,N₀,all⟩ := U.approximations C.width C.width_pos C.s C.e C.Q₀ C.multiple
    (norm_extend q) ((le_max_right _ _).trans C.size)
  obtain ⟨N,hN,h',prec,_⟩ := C.choose_height a₀ N₀
  obtain ⟨S,P,H⟩ := all N hN
  let : IsAdicComplete (principalAdicIdeal π) R :=
    (show 𝔪 = principalAdicIdeal π from hp.maximalIdeal_eq) ▸ ‹IsAdicComplete 𝔪 R›
  obtain ⟨S',sub,A,ca,un,det,red⟩ :=
    global_lift M c tr cheb laws S H.req a₀ ρ χ.rangeRestrict (C.atHeight N h') P
      ((le_max_right _ _).trans depth) prec Subtype.val_injective H.lc cc H.red H.det
      H.full H.sp H.sd H.charts
  exact ⟨S',A,H.req.mono sub,ca,un,det,red⟩

variable [CompactSpace R] [Module.Finite ℤ_[p] R]
theorem proposition_10_1 (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
    (c : Cross K p) (tr : Transitive K) (cheb : FrobeniusClasses K)
    (laws : ∃ inv, FFTheorems (GlobalProof.FF.places K) (cyclotomic K Ω p) R inv)
    (hinj : Function.Injective (algebraMap ℤ_[p] R)) (hE : Continuous (algebraMap R E))
    (hp : Irreducible π) (hi : IsAdic 𝔪)
    (hn : 2 ≤ n) (card : n^2 < Nat.card κ)
    {A : Gal(AlgebraicClosure K/K) →* GL (Fin n) κ} {δ : Gal(AlgebraicClosure K/K) →* Rˣ}
    (hA : Uniform p M π A δ) : FixedLift M A δ := by
  let : Fintype κ := Fintype.ofFinite _
  let : Finite δ.range := hA.finite
  let : TopologicalSpace δ.range := ⊥
  let : DiscreteTopology δ.range := ⟨rfl⟩
  have hd : Continuous δ.rangeRestrict := by
    apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [hA.continuous.eventually_eq g] with x hx
    exact Subtype.ext hx
  have adic : IsAdic (Ideal.span {π}) := hp.maximalIdeal_eq ▸ hi
  rw [Nat.card_eq_fintype_card] at card
  obtain ⟨C⟩ := GlobalProof.function_field_precision F₀ c.ne δ.range.subtype hn card hp adic hinj
    (Tower.scalar_continuous hinj hi) hE A δ.rangeRestrict hA.residual hd
  exact stop_uniform c tr cheb laws hp hA hd C

#print axioms proposition_10_1
end GlobalProof.FF
end
