module

public import GlobalProof.StopCPlaces
public import GlobalProof.FFArCurve
public import NewProof.SelmerLawTate
public import NewProof.SelmerAbsoluteLift
public import NewProof.SelmerSeedBridge

@[expose] public section


/-!
# Finite descent for representations of a global function field

A finite-level representation and compatible local families are given.
The output is a continuous integral lift with the marked determinant,
unramified outside a finite enlargement of the initial support.
-/
noncomputable section
namespace GlobalProof.FF
open NewProof NewProof.Selmer Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 11500
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 110000

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {R n Δ : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℤ_[p] R]
  [Group Δ] [TopologicalSpace R] [TopologicalSpace Δ]
  {δ : Δ →* Rˣ} {π : R} {i j : n}
  [IsTopologicalRing R] [DiscreteTopology Δ] [Finite (ResidueField R)]
  [CharP (ResidueField R) p] [IsAdicComplete (principalAdicIdeal π) R] [Finite Δ]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
local notation "𝔪" => maximalIdeal R

theorem global_lift (M : Frame K) (c : Cross K p) (T : Transitive K)
    (C : FrobeniusClasses K) (ar : ∃ inv, FFTheorems (places K) ε R inv)
    (S₀ : Finset (FinPrime K)) (hne : S₀.Nonempty) (a₀ : ℕ)
    (ρ : Γ →* GL n (ResidueField R)) (d : Γ →* Δ)
    (A : Triples.Setup δ (ρ.prod (d.prod ε)).range π i j)
    (P : Γ →* GL n (Graded.trunc 𝔪 A.N))
    (depth : A.tameDepth ≤ a₀) (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1))
    (δinj : Function.Injective δ) (lc : IsLocallyConstant P) (hd : Continuous d)
    (res : ∀ g, GeneralLinearGroup.map (Graded.res 𝔪 A.positive) (P g) = ρ g)
    (det : ∀ g, GeneralLinearGroup.det (P g) =
      Units.map (Graded.proj 𝔪 A.N).toMonoidHom (δ (d g)))
    (full : (Graded.joint ρ (δ.comp d) ε).map P = Graded.gamma (Graded.layerIdeal 𝔪 A.N) 1)
    (sp : M.sites.Supported S₀ P) (sd : M.sites.Supported S₀ d)
    (charts : ∀ v ∈ S₀, ∃ b, M.sites.prime b = v ∧
      ∃ U : M.sites.decomp b →* GL n R,
        Mixed.LocalLift (M.sites.decomp b) P (δ.comp d) U ∧ ∃ a ≤ a₀,
        Nonempty (Local.Family π (2*A.W-1) a (Fintype.card n ^ 2 - 1) U)) :
    ∃ S : Finset (FinPrime K), S₀ ⊆ S ∧ ∃ U : Γ →* GL n R,
      Continuous U ∧ M.sites.Supported S U ∧
      (∀ g, GeneralLinearGroup.det (U g) = δ (d g)) ∧
      (∀ g, GeneralLinearGroup.map (residue R) (U g) = ρ g) := by
  classical
  let : CompactSpace Γ := ag_compact K
  obtain ⟨F,hr,hfd,hfu,V⟩ := Triples.Setup.seed_bridge A M.sites (places K) S₀ kind a₀ ρ d ε
    rfl δinj P lc hd (cyclotomicCharacter.continuous p K (AlgebraicClosure K))
    res det full sp sd (M.cyclotomic_supported c S₀) (M.outside S₀) (M.maps T) charts
  have hB : Nonempty ((places K).Arithmetic S₀ F.data.seed.u) := by
    rw [hfu]
    exact ⟨M.arithmetic c T C S₀⟩
  have hL : Nonempty (Standard.Laws (places K) S₀ F.data.seed.u π) := by
    rw [hfu]
    exact M.ffLaws (fun v => cyclo_inertia c (base v)) ar hne π
  obtain ⟨B⟩ := hB
  obtain ⟨L⟩ := hL
  obtain ⟨W,⟨t⟩⟩ := Triples.Setup.FixedSeed.from_laws (F := F) (a₀ := a₀) B (signature S₀) L
  obtain ⟨S,sub,_,U,cont,un,det',res'⟩ := Triples.Setup.FixedSeed.from_initial W t depth prec
    (fun v h => Classical.choice (V v h))
  rw [hfd] at det'
  rw [hr] at res'
  exact ⟨S,sub,U,cont,M.supported T un,det',res'⟩

#print axioms global_lift
#check global_lift
end GlobalProof.FF
end
