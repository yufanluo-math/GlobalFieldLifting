module

public import NewProof.FiniteMarks
public import NewProof.LocalRegularFamily

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The depth is uniform over the entire history of local centres.
No final height, support, or list of new primes occurs in its choice. -/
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

variable [Fact p.Prime] [CharP (ResidueField R) p] [Module (ZMod p) (R ⧸ maximalIdeal R)]
    {ρ : Gal(Ω/K) →* GL ι (ResidueField R)} {hh : 2 ≤ h}
    (Z : Anchor (M.sites Ω) Sa S₀ p π hh ρ δ P₀ mark z (PadicTag M p π))
    {N : ℕ} {P : Gal(Ω/K) →* GL ι (trunc (maximalIdeal R) N)}

open LiftingAudit
variable [Algebra ℤ_[p] R] {i j' : ι} {s e : ℕ} {Q : ℤ_[p]}
    {t : ℤ_[p] → SpecialLinearGroup ι R}

theorem uniform_depth (E : Type) [Field E] [Algebra R E] [IsFractionRing R E] [CharZero E]
    (D : M.Presentations p) (hW : ∀ v h j, (D v h j).W.Normal)
    (hs : ContainsRequired p Sa) (hp : Irreducible π) (hi : IsAdic 𝔪)
    (hw : 0 < w) (hd : w ≤ s-e) (hij : i ≠ j')
    (reg : RegularMatrices (algebraMap ℤ_[p] R) π s e i j' Q t) :
    ∃ (plus minus : InfinitePlace K → ℕ) (a₀ : ℕ),
      (∀ x, plus x + minus x = Fintype.card ι) ∧ max w (AuxTame.depth s w) ≤ a₀ ∧
      ∀ b : Branch K Ω, ∀ σ : (M.sites Ω).decomp b →* GL ι R,
        Continuous σ → (∀ g, GeneralLinearGroup.map (residue R) (σ g) = ρ g) →
        MarkedAt (M.sites Ω) b 𝔪 mark z σ →
        Z.tracked placeNorm s hij (algebraMap ℤ_[p] R Q) t b σ →
        ∃ d ≤ a₀, Nonempty (Family π w d ((kind p plus minus ((M.sites Ω).prime b)).rank γ) σ) := by
  have he : principalAdicIdeal π = 𝔪 := hp.maximalIdeal_eq.symm
  let : IsAdicComplete (principalAdicIdeal π) R := he.symm ▸ ‹IsAdicComplete 𝔪 R›
  have ad : IsAdic (principalAdicIdeal π) := he.symm ▸ hi
  obtain ⟨plus,minus,u,sign,F⟩ := originals_uniform Z.chosen E hp hi hw (fun x => Z.old (hs.2 x))
  obtain ⟨u',F'⟩ := marked_uniform Z D hs hp hi w
  let a₀ := max (max u u') (max w (AuxTame.depth s w))
  refine ⟨plus,minus,a₀,sign,le_max_right _ _,?_⟩
  intro b σ hc hρ hg hist
  rcases hist with ⟨l,rfl⟩ | old | ⟨out,T,hr⟩
  · obtain ⟨d,h',H⟩ := F' l σ hc hρ (hg l rfl).2
    rw [away_rank (ι:=ι) hs _ (Z.out l)]
    exact ⟨d,h'.trans ((le_max_right _ _).trans (le_max_left _ _)),H⟩
  · obtain ⟨d,h',H⟩ := F b σ old
    exact ⟨d,h'.trans ((le_max_left _ _).trans (le_max_left _ _)),H⟩
  · have ho : (M.sites Ω).prime b ∉ Sa := fun h => out (Z.old h)
    rw [away_rank (ι:=ι) hs _ ho]
    exact ⟨AuxTame.depth s w,(le_max_right _ _).trans (le_max_right _ _),
      Orientation.regular_family D hW hs b ho hp ad hw hd hij reg T σ hc hr⟩

#print axioms uniform_depth
end NewProof.Number
end
