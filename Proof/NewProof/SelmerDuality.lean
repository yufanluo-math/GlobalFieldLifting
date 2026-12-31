module

public import NewProof.SelmerSupportFamily

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compact duality with the Tate localizations used in the count

The dual pairing tested against a supported tuple is required to
transpose to the usual sum of local Tate pairings, up to sign. We
derive the actual annihilator from the integral lattice embedding.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.Source.Families
open Matrix LiftingAudit LiftingAudit.SeedRootPowerLayers IsLocalRing NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
  {V : Type} {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {P : A.Source G} {loc : ∀ v, L v →* G} {a₀ : ℕ}
  [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)] [Fintype V]
  [Finite (ResidueField R)] {hloc : ∀ v, Continuous (loc v)}
  (F : P.Families loc a₀) (M : P.Global loc hloc)

abbrev test (v : V) : F.conditions hloc v →+ (P.Y A.W).H1 →+ RationalCircle :=
  (((M.tate A.W v).pair.flip.comp
    ((P.Y A.W).res (loc v) (hloc v)).toAddMonoidHom).flip).comp (F.localClass hloc v)

/-- Compact Poitou–Tate at width W with transpose on the local
classes. The equivalence of the two zero tests permits either sign. -/
structure Duality where
  pair : (F.window hloc).H2c →+ (P.Y A.W).H1 →+ RationalCircle
  balanced : ∀ (r : R) x y, pair (principalAdicMk π A.W r • x) y = pair x (r • y)
  perfect : Function.Surjective pair.flip
  transpose : ∀ z y, pair (localBoundary (F.window hloc) (F.conditions hloc) z) y = 0 ↔
    ∑ v, F.test M v (z v) y = 0

theorem annihilator (agree : M.Z = F.lattices hloc M.finiteT) (y : (P.Y A.W).H1) :
    y ∈ M.Y A.W ↔ ∀ v z, F.test M v z y = 0 := by
  change (∀ v, (P.Y A.W).res (loc v) (hloc v) y ∈
    perp (M.tate A.W v) (M.Z.conditions.image A.W v)) ↔ _
  rw [agree]
  constructor
  · intro h v z
    exact h v _ ((F.identifies hloc M.finiteT v _).mpr ⟨z,rfl⟩)
  · intro h v x hx
    obtain ⟨z,rfl⟩ := (F.identifies hloc M.finiteT v x).mp hx
    exact h v z

def compact (agree : M.Z = F.lattices hloc M.finiteT) (dual : F.Duality M) :
    let _ := P.topAction
    let _ := P.topScalarTower
    CompactPairing (F := F.window hloc) (F.conditions hloc) (M.Y A.W) := by
  let _ := P.topAction
  let _ := P.topScalarTower
  exact {
    pair := dual.pair
    balanced := by
      intro r x y
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective r
      exact dual.balanced a x y
    perfect := dual.perfect
    test := F.test M
    transpose := dual.transpose
    selmer := F.annihilator M agree
  }

theorem fixed [IsAdicComplete (principalAdicIdeal π) R]
    (agree : M.Z = F.lattices hloc M.finiteT) (dual : F.Duality M)
    (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1))
    (killed : ∀ y ∈ M.Y A.W, π ^ (A.W-1) • y = 0) :
    ∃ ρ : G →* GL n R, Continuous ρ ∧
      (∀ g, GeneralLinearGroup.det (ρ g) = δ (P.seed.d g)) ∧
      (∀ j, ∀ hj : j + (A.W-1) ≤ A.N, ∀ g,
        GeneralLinearGroup.map (principalAdicMk π j) (ρ g) =
          red π (show j ≤ A.N by omega) (P.seed.P g)) ∧
      ∀ v j, ∃ σ ∈ (F.localFamily v).members, ∀ x,
        GeneralLinearGroup.map (principalAdicMk π j) (ρ (loc v x)) =
          GeneralLinearGroup.map (principalAdicMk π j) (σ x) := by
  let _ := P.topAction
  let _ := P.topScalarTower
  exact Support.fixed_result A.target.irred.ne_zero i (F.top hloc) A.adic A.target.width prec
    F.stage (F.conditions hloc) (F.cobound hloc) (F.realizes hloc) (M.Y A.W)
    (F.compact M agree dual) killed

#print axioms annihilator
#print axioms fixed
end NewProof.Selmer.Triples.Setup.Source.Families
