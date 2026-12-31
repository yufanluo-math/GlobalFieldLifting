module

public import NewProof.FiniteUniform
public import NewProof.FiniteDuality

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Proposition 10.1. This argument uses only the published arithmetic
laws, the valuation-ring hypotheses and the property stated by
Proposition 9.4. Even the list of real signatures can vary with N. -/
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


omit [Fact p.Prime] [TopologicalSpace R] in
theorem enlarge_admissible {S' : Finset (Local.Place K)}
    (a : Admissible p M ρ χ S) (sub : S ⊆ S') : Admissible p M ρ χ S' :=
  ⟨⟨fun v hv => sub (a.1.1 v hv),fun x => sub (a.1.2 x)⟩,
   fun b hb => a.2.1 b fun h => hb (sub h), fun b hb => a.2.2 b fun h => hb (sub h)⟩

variable [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [IsTopologicalRing R] [T2Space R] [CharZero R]
    [Algebra ℤ_[p] R]

omit [CharZero R] in
theorem stop_uniform (pres : M.Presentations p) (hwild : ∀ v h j, (pres v h j).W.Normal)
    (laws : Duality u l p π) (hp : Irreducible π) (U : Uniform u l p M π ρ χ)
    [TopologicalSpace χ.range] [DiscreteTopology χ.range]
    (cc : Continuous χ.rangeRestrict)
    {i j : Fin n}
    (C : Selmer.Triples.Precision χ.range.subtype
      (ρ.prod (χ.rangeRestrict.prod (cyclotomic K Ω p))).range π i j) :
    FixedLift u l p M ρ χ := by
  let : Finite χ.range := U.finite
  have q : Norm ρ χ.rangeRestrict C.Q₀ C.s C.e :=
    ⟨C.positive,C.ram,(le_max_left _ _).trans C.size,C.base,C.target.norm⟩
  obtain ⟨a₀,depth,N₀,all⟩ := U.approximations C.width C.width_pos C.s C.e C.Q₀ C.multiple
    (norm_extend q) ((le_max_right _ _).trans C.size)
  obtain ⟨N,hN,h',prec,_⟩ := C.choose_height a₀ N₀
  obtain ⟨S,P,plus,minus,ad,_,_,H⟩ := all N hN
  obtain ⟨law⟩ := laws S H.req
  let : IsAdicComplete (principalAdicIdeal π) R :=
    (show 𝔪 = principalAdicIdeal π from hp.maximalIdeal_eq) ▸ ‹IsAdicComplete 𝔪 R›
  have sd : (X₀).Supported S χ.rangeRestrict := fun b hb g hg => Subtype.ext (H.sd b hb g hg)
  obtain ⟨S',sub,A,ca,det,red⟩ :=
    quotient_lift u l S plus minus a₀ ρ χ.rangeRestrict (C.atHeight N h') (P.comp ((Y₀).proj S))
      law M H.req M.chebotarev pres hwild ((le_max_right _ _).trans depth) prec
      Subtype.val_injective H.lc cc H.red H.det H.full H.sp sd H.charts
  exact ⟨S',A,enlarge_admissible ad sub,ca,det,red⟩

variable [CompactSpace R] [Module.Finite ℤ_[p] R]
theorem proposition_10_1 (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (j : ∀ v : FinPlace K, FinEmbedding (AlgebraicClosure K) v)
    (t : ∀ w : InfinitePlace K, InfEmbedding (AlgebraicClosure K) w)
    (pres : M.Presentations p) (hwild : ∀ v h j, (pres v h j).W.Normal)
    (laws : Duality j t p π)
    (hinj : Function.Injective (algebraMap ℤ_[p] R)) (hE : Continuous (algebraMap R E))
    (hp : Irreducible π) (hi : IsAdic 𝔪)
    (hn : 2 ≤ n) (card : n^2 < Nat.card κ)
    {A : Gal(AlgebraicClosure K/K) →* GL (Fin n) κ} {δ : Gal(AlgebraicClosure K/K) →* Rˣ}
    (hA : Uniform j t p M π A δ) : FixedLift j t p M A δ := by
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
  obtain ⟨C⟩ := Selmer.Triples.number_field_precision δ.range.subtype hn card hp adic hinj
    (Tower.scalar_continuous hinj hi) hE A δ.rangeRestrict hA.residual hd
  exact stop_uniform j t pres hwild laws hp hA hd C

#print axioms proposition_10_1

end NewProof.Number
end
