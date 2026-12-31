module

public import GlobalProof.PrimeData
public import NewProof.LocalSiteFamilies
public import NewProof.MixedAnchor
public import NewProof.FiniteOriginal

@[expose] public section


/-!
# Fixed inertia and a uniform depth at the finitely many original and marked primes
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
set_option maxHeartbeats 3800000
variable {p r h w : ℕ} {ι R : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [TopologicalSpace R] [IsTopologicalRing R] {π : R}
    {Sa : Finset (FinPrime K)} {M : Frame K}
variable [CharZero R] [T2Space R] [Finite (ResidueField R)]
    [IsAdicComplete (maximalIdeal R) R] [Nonempty ι]
local notation "X₀" => M.sites
local notation "κ" => ResidueField R
local notation "𝔪" => maximalIdeal R
local notation "γ" => Fintype.card ι ^ 2 - 1

variable {S₀ : Finset (FinPrime K)} {P₀ : Gal(AlgebraicClosure K/K) →* GL ι (trunc (maximalIdeal R) h)}
    {δ : Gal(AlgebraicClosure K/K) →* Rˣ} {mark : ι → GlobalProof.FF.Branch K} {z : Rˣ}
    {b : GlobalProof.FF.Branch K}

theorem at_original (M : Frame K) (hp : Irreducible π) (hi : IsAdic 𝔪) (w : ℕ)
    (b : GlobalProof.FF.Branch K) (σ : M.sites.decomp b →* GL ι R) (hc : Continuous σ) :
    ∃ d, w ≤ d ∧ Nonempty (Family π w d γ σ) := by
  let : (I b.1).Normal := I_normal _
  let : CompactSpace (D b.1) := decomposition_compact K b.1.w
  exact NewProof.Local.away_family (M.shifted b.1 b.2) hp hi w σ hc

variable (Y : Selection M.sites S₀ P₀ δ mark z (fun _ _ => True))

theorem originals_uniform (hp : Irreducible π) (hi : IsAdic 𝔪) (w : ℕ) :
    ∃ u : ℕ, ∀ b : GlobalProof.FF.Branch K, ∀ σ : M.sites.decomp b →* GL ι R,
      InitialClass M.sites S₀ P₀ δ mark z (fun _ _ => True) Y b σ →
      ∃ d ≤ u, Nonempty (Family π w d γ σ) := by
  choose k _ hF using fun v : S₀ => at_original M hp hi w (Y.atPrime v) (Y.rep v)
    (NewProof.Number.center_continuous hi (Y.lifts v))
  obtain ⟨u,hu⟩ := Finite.exists_le k
  refine ⟨u,?_⟩
  rintro b σ ⟨v,eq,C,tr⟩
  subst b
  obtain ⟨F⟩ := hF v
  have eq' : σ = (MulAut.conj C).toMonoidHom.comp (Y.rep v) := MonoidHom.ext tr
  refine ⟨k v,hu v,?_⟩
  rw [eq']
  exact ⟨F.conjugate C⟩

variable [Fact p.Prime] [CharP (ResidueField R) p]

theorem marked_family (M : Frame K) (c : Cross K p) (b : GlobalProof.FF.Branch K)
    (hp : Irreducible π) (hi : IsAdic (maximalIdeal R)) (w : ℕ) (j : ι) (a : Rˣ) :
    ∃ d, w ≤ d ∧ ∀ σ : M.sites.decomp b →* GL ι R, Continuous σ →
      (∀ g : M.sites.decomp b, g.val ∈ M.sites.inertia b →
        GeneralLinearGroup.map (residue R) (σ g) = 1) →
      Mixed.DiagonalTarget M.sites b (maximalIdeal R) j a σ →
      Nonempty (Family π w d (Fintype.card ι ^ 2 - 1) σ) := by
  let : (I b.1).Normal := I_normal _
  let : CompactSpace (D b.1) := decomposition_compact K b.1.w
  obtain ⟨d,hd,h⟩ := marked_inertia (M.tame b.1) (M.degree b.1) (M.coprime _ c.pos c.ne)
    hp hi w (NewProof.Trunc.pivot j a)
  refine ⟨d,hd,?_⟩
  rintro σ hc hr ⟨C,_,ht,_⟩
  exact h σ hc (fun g hg => hr g ⟨g,hg,rfl⟩) ⟨C,ht⟩

variable [Module (ZMod p) (R ⧸ maximalIdeal R)]
    {ρ : Gal(AlgebraicClosure K/K) →* GL ι (ResidueField R)} {hh : 2 ≤ h}
    (Z : Anchor M.sites Sa S₀ p π hh ρ δ P₀ mark z (fun _ _ => True))
    {N : ℕ} {P : Gal(AlgebraicClosure K/K) →* GL ι (trunc (maximalIdeal R) N)}

include Z in
theorem marked_uniform (c : Cross K p)
    (hp : Irreducible π) (hi : IsAdic 𝔪) (w : ℕ) :
    ∃ u, ∀ l : ι, ∀ (σ : M.sites.decomp (mark l) →* GL ι R),
      Continuous σ → (∀ g, GeneralLinearGroup.map (residue R) (σ g) = ρ g) →
      DiagonalTarget M.sites (mark l) 𝔪 l z σ →
      ∃ d ≤ u, Nonempty (Family π w d γ σ) := by
  choose d _ F using fun l => marked_family M c (mark l) hp hi w l z
  obtain ⟨u,hu⟩ := Finite.exists_le d
  refine ⟨u,?_⟩
  intro l σ hc hr ht
  exact ⟨d l,hu l,F l σ hc (fun g hg => (hr g).trans (Z.residual _ (Z.out l) g hg)) ht⟩

#print axioms marked_uniform
end GlobalProof.FF
end
