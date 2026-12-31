module

public import GlobalProof.PrimeData
public import NewProof.LocalRegularFamily

@[expose] public section


/-!
# Uniform families at the regular primes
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
open LiftingAudit
variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [TopologicalSpace R] [IsTopologicalRing R] {π : R} {i c : n} {w s e : ℕ}
  {Q₀ : ℤ_[p]} {t : ℤ_[p] → SpecialLinearGroup n R}
  [Finite (ResidueField R)] [CharP (ResidueField R) p]
  [IsAdicComplete (principalAdicIdeal π) R]
  {M : Frame K}

theorem regular_family (b : GlobalProof.FF.Branch K)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hw : 0 < w)
    (hd : w ≤ s-e) (hic : i ≠ c) (reg : Mixed.RegularMatrices (algebraMap ℤ_[p] R) π s e i c Q₀ t)
    (T : Mixed.PrimeData M.sites b p (norm (M.sites.prime b)))
    (σ : M.sites.decomp b →* GL n R) (hc : Continuous σ)
    (hr : Mixed.RegularSite M.sites b T s hic (algebraMap ℤ_[p] R Q₀) t σ) :
    Nonempty (Family π w (AuxTame.depth s w) (Fintype.card n ^ 2 - 1) σ) := by
  let : CompactSpace (D b.1) := decomposition_compact K b.1.w
  let B := M.tame b.1
  let : (Selmer.Primary.kernel B p).Normal :=
    Selmer.Primary.normal B (I_normal _) (M.wildNormal b.1) p
  exact regular_family_from_source (X := M.sites) (b := b) (H := D b.1) ((Selmer.Primary.tame B (M.degree b.1) p).shifted b.2)
    (MulEquiv.refl (D b.1)) (by exact continuous_id) rfl rfl hπ hi hw hd hic reg T σ hc hr

#print axioms regular_family
end GlobalProof.FF
end
