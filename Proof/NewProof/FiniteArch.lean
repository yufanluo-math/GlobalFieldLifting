module

public import NewProof.FiniteFamilies
public import NewProof.SelmerKind
public import NewProof.LocalSites
public import NewProof.LocalPrimeData

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Ranks in a fixed number-field signature. At a real prime we keep
the two multiplicities for the chosen representation, including in
residue characteristic two. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Local IsLocalRing
open NumberField GroundTheory.ProfCoh NewProof.Selmer.Number NewProof.Mixed NewProof.Graded
open scoped Padic Classical
set_option maxRecDepth 5800
set_option maxHeartbeats 3800000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p r h w : ℕ} {ι R D : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {π : R}
    {S : Finset (FinPlace K)} {Sa : Finset (Local.Place K)}
    {M : Orientation K} {j : ∀ v : FinPlace K, FinEmbedding Ω v}
    {l : ∀ w : InfinitePlace K, InfEmbedding Ω w}

variable [CharZero R] [T2Space R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] [Nonempty ι]
local notation "X₀" => M.sites Ω
local notation "κ" => ResidueField R
local notation "𝔪" => maximalIdeal R
local notation "γ" => Fintype.card ι ^ 2 - 1

def RankAt (ι : Type) [Fintype ι] (p : ℕ) (a b : ℕ) (v : Local.Place K) :=
  (kind p (fun _ => a) (fun _ => b) v).rank (Fintype.card ι ^ 2 - 1)

omit [DecidableEq ι] [Nonempty ι] in
theorem rank_at (plus minus : InfinitePlace K → ℕ)
    {a b : ℕ} (v : Local.Place K)
    (e : ∀ x : InfinitePlace K, v = Sum.inr x → a = plus x ∧ b = minus x) :
    RankAt ι p a b v = (kind p plus minus v).rank γ := by
  cases v with
  | inl x => rfl
  | inr x => obtain ⟨rfl,rfl⟩ := e x rfl; rfl

omit [T2Space R] [Finite (ResidueField R)] [IsAdicComplete (maximalIdeal R) R] [Nonempty ι] in
theorem arch_family (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E]
    (hp : Irreducible π) (hw : 0 < w) (x : InfinitePlace K) (i : InfEmbedding Ω x)
    (σ : (M.sites Ω).decomp (.infinite x i) →* GL ι R) :
    ∃ a b d, a+b = Fintype.card ι ∧ w ≤ d ∧
      Nonempty (Family π w d (RankAt ι p a b (.inr x)) σ) := by
  let H := (M.sites Ω).decomp (.infinite x i)
  have hc : Nat.card H = Nat.card (InfGroup x) :=
    Nat.card_congr (identify (atInf i) (atInf_injective i) (D:=H) rfl).symm.toEquiv
  rcases x.isReal_or_isComplex with hr | hz
  · obtain ⟨a,b,d,he,hd,hF⟩ := two_signs E hp hw (hc.trans ((closure_degree x).1 hr)) σ
    refine ⟨a,b,d,he,hd,?_⟩
    unfold RankAt
    rw [kind_real _ _ _ x hr]
    exact hF
  · let : Subsingleton H := (Nat.card_eq_one_iff_unique.mp (hc.trans ((closure_degree x).2 hz))).1
    refine ⟨Fintype.card ι,0,w,Nat.add_zero _,le_rfl,?_⟩
    unfold RankAt
    rw [kind_complex _ _ _ x hz]
    exact ⟨complex_family π hp.ne_zero σ w⟩

#print axioms arch_family
end NewProof.Number
end
