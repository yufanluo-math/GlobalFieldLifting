module

public import NewProof.FiniteArch
public import NewProof.TowerTag
public import NewProof.LocalSiteFamilies

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Pass from the pointwise choices of families at the original
support to one bound for every subsequent integral conjugate. -/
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

variable {S₀ : Finset (Local.Place K)} {P₀ : Gal(Ω/K) →* GL ι (trunc (maximalIdeal R) h)}
    {δ : Gal(Ω/K) →* Rˣ} {mark : ι → Branch K Ω} {z : Rˣ}
    {b : Branch K Ω}

theorem at_original (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E]
    (hp : Irreducible π) (hi : IsAdic 𝔪) (hw : 0 < w) (b : Branch K Ω)
    (σ : (M.sites Ω).decomp b →* GL ι R) (hc : Continuous σ) (tag : PadicTag M p π b σ) :
    ∃ a c d, a+c = Fintype.card ι ∧ w ≤ d ∧
      Nonempty (Family π w d (RankAt ι p a c ((M.sites Ω).prime b)) σ) := by
  cases b with
  | infinite x i => exact arch_family E hp hw x i σ
  | finite v i l =>
    refine ⟨Fintype.card ι,0,?_⟩
    by_cases hv : Above p v
    · obtain ⟨d,hd,hF⟩ := tag v rfl hv w
      have he : RankAt ι p (Fintype.card ι) 0 (.inl v) = padicRank ι v := by
        unfold RankAt padicRank
        rw [kind_above _ _ v hv]
        simp only [Selmer.PlaceKind.rank]
        ring
      rw [show (M.sites Ω).prime (.finite v i l) = Sum.inl v from rfl,he]
      exact ⟨d,Nat.add_zero _,hd,hF⟩
    · obtain ⟨d,hd,hF⟩ := M.finite_family v i l hp hi w σ hc
      unfold RankAt
      rw [show (M.sites Ω).prime (.finite v i l) = Sum.inl v from rfl,kind_away _ _ v hv]
      exact ⟨d,Nat.add_zero _,hd,hF⟩

variable (Y : Selection (M.sites Ω) S₀ P₀ δ mark z (PadicTag M p π))

theorem originals_uniform (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E]
    (hp : Irreducible π) (hi : IsAdic 𝔪) (hw : 0 < w) (inf : ∀ x, Sum.inr x ∈ S₀) :
    ∃ (plus minus : InfinitePlace K → ℕ) (u : ℕ),
      (∀ x, plus x + minus x = Fintype.card ι) ∧
      ∀ b : Branch K Ω, ∀ σ : (M.sites Ω).decomp b →* GL ι R,
        InitialClass (M.sites Ω) S₀ P₀ δ mark z (PadicTag M p π) Y b σ →
        ∃ d ≤ u, Nonempty (Family π w d ((kind p plus minus ((M.sites Ω).prime b)).rank γ) σ) := by
  choose a c k he hd hF using fun v : S₀ => at_original E hp hi hw (Y.atPrime v) (Y.rep v)
    (center_continuous hi (Y.lifts v)) (Y.tag v)
  obtain ⟨u,hu⟩ := Finite.exists_le k
  let plus (x : InfinitePlace K) := a ⟨.inr x,inf x⟩
  let minus (x : InfinitePlace K) := c ⟨.inr x,inf x⟩
  refine ⟨plus,minus,u,fun x => he ⟨.inr x,inf x⟩,?_⟩
  rintro b σ ⟨v,eq,C,tr⟩
  subst b
  obtain ⟨F⟩ := hF v
  have hr := rank_at (p:=p) (ι:=ι) plus minus (a:=a v) (b:=c v)
    ((M.sites Ω).prime (Y.atPrime v)) (by
      intro x h
      have e : v = ⟨.inr x,inf x⟩ := Subtype.ext ((Y.at_eq v).symm.trans h)
      rw [e]
      exact ⟨rfl,rfl⟩)
  have eq' : σ = (MulAut.conj C).toMonoidHom.comp (Y.rep v) := MonoidHom.ext tr
  refine ⟨k v,hu v,?_⟩
  rw [← hr,eq']
  exact ⟨F.conjugate C⟩

#print axioms originals_uniform
end NewProof.Number
end
