module

public import NewProof.SelmerLawCompact
public import NewProof.SelmerSiteTate

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Construction of all varying-support inputs from single-level laws
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.FixedSeed
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 8800
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 55000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {Place : Type} {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  {X : Places Γ L} {S₀ S T : Finset Place}
  [∀ v, IsTopologicalGroup (L v)] {kind : Place → PlaceKind} {a₀ : ℕ}
  {F : A.FixedSeed X S₀}
  [Finite (ResidueField R)] [DecidableEq Place]

variable [CharP (ResidueField R) p] 
  (Laws : Standard.Laws X S₀ F.data.seed.u π) (χ : Primitive π (2*A.W-1))
  {j : ℕ}
variable (B : X.Arithmetic S₀ F.data.seed.u) (sig : Signature S₀ kind)

def cohomology : F.Cohomology a₀ B sig where
  count s := s.count Laws χ
  reciprocity s := s.reciprocity Laws χ B sig
  compact s := s.compact Laws χ sig

theorem from_laws (Laws : Standard.Laws X S₀ F.data.seed.u π) :
    ∃ C : F.Cohomology a₀ B sig, Nonempty C.Tate := by
  obtain ⟨θ⟩ := Primitive.exists_of_pos F.data.seed.irred
    (show 0 < 2*A.W-1 by have := A.target.width; omega)
  let C : F.Cohomology a₀ B sig := cohomology Laws θ B sig
  refine ⟨C,⟨⟨fun v g z => Laws.inv v g (fun a b => θ.lower A.W (z a b)),?_,?_,?_⟩⟩⟩
  · intro s v x y
    exact s.cup Laws θ (Source.Families.fits A) v x y
  · intro s v
    change Function.Injective (s.pairing Laws θ A.W v).pair.flip
    rw [s.pairing_eq Laws θ (Source.Families.fits A)]
    exact (s.tateData Laws θ (Source.Families.fits A)).perfect v
  · intro s v hv
    change UnramifiedCup (T := s.source.LocalT s.atPlace s.continuous A.W v)
      (D := s.source.LocalY s.atPlace s.continuous A.W v)
      (X.inertia v) (s.pairing Laws θ A.W v)
    rw [s.pairing_eq Laws θ (Source.Families.fits A)]
    exact Laws.unramified s.S s.sub s.frame s.source.seed.u rfl
      (s.source.T A.W) (s.source.Y A.W) A.W (s.source.coefficient θ (Source.Families.fits A)) v hv

#print axioms cohomology
#print axioms from_laws
end NewProof.Selmer.Triples.Setup.FixedSeed
