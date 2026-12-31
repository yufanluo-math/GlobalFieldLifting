module

public import NewProof.RealFamilyRank
public import NewProof.FiniteProperty
public import NewProof.SelmerPadicDegree
public import NewProof.LocalPull

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Ranks at the actual completions in Proposition 9.4
-/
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

/-- The dimension in each of the four cases of Lemma 9.2.
At a real prime the sign multiplicities refer to the specified member. -/
def RankFormula (p : ℕ) [Fact p.Prime] (v : Local.Place K)
    (σ : GroupAt v →* GL (Fin n) R) (t : ℕ) : Prop :=
  (∀ y : FinPlace K, v = .inl y → Above p y →
    t = (1 + localDegree y) * (n^2-1) ∧
    ∀ [Algebra ℚ_[p] (y.adicCompletion K)], t = (1 + Module.finrank ℚ_[p] (y.adicCompletion K)) * (n^2-1)) ∧
  (∀ y : FinPlace K, v = .inl y → ¬ Above p y → t = n^2-1) ∧
  (∀ x : InfinitePlace K, v = .inr x → x.IsReal → SignRank σ t) ∧
  (∀ x : InfinitePlace K, v = .inr x → x.IsComplex → t = 0)

variable [CharZero R] [IsTopologicalRing R]

theorem rank_formula (hp : Irreducible π) (plus minus : InfinitePlace K → ℕ)
    {v : Local.Place K} {σ : GroupAt v →* GL (Fin n) R}
    (F : Family π w a ((kind p plus minus v).rank (n^2-1)) σ)
    (τ : GroupAt v →* GL (Fin n) R) (h : τ ∈ F.members) :
    RankFormula p v τ ((kind p plus minus v).rank (n^2-1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro y rfl hy
    rw [kind_above _ _ y hy]
    constructor
    · simp only [Selmer.PlaceKind.rank,add_mul,one_mul]
    · intro _
      rw [← localDegree_padic p y hy]
      simp only [Selmer.PlaceKind.rank,add_mul,one_mul]
  · rintro y rfl hy
    rw [kind_away _ _ y hy]
    rfl
  · rintro x rfl hx
    let : T2Space (GroupAt (Sum.inr x)) := inferInstanceAs (T2Space (InfGroup x))
    exact F.sign_rank hp (show Nat.card (InfGroup x) = 2 from (closure_degree x).1 hx) τ h
  · rintro x rfl hx
    rw [kind_complex _ _ p x hx]
    rfl

#print axioms rank_formula
end NewProof.Number
end
