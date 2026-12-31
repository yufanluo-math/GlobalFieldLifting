module

public import NewProof.SelmerLawCount
public import NewProof.SelmerReciprocity

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compact duality on the actual cochain cone

Localizing an arbitrary global class gives reciprocity. Restricting
the compact transpose to the allowed cocycles gives the obstruction
pairing used by the lifting induction.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup.FixedSeed.State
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

variable [CharP (ResidueField R) p] (s : F.State kind a₀)
  (Laws : Standard.Laws X S₀ F.data.seed.u π) (χ : Primitive π (2*A.W-1))
  {j : ℕ}
open NewProof.Window
open scoped NewProof.Window
variable (B : X.Arithmetic S₀ F.data.seed.u) (sig : Signature S₀ kind)

abbrev compactData :=
  (s.tateData Laws χ (Source.Families.fits A)).compact n
    (s.families.window s.continuous).Q (s.families.window s.continuous).hQ
    (matrixEquiv π A.W i)
    (s.source.matrix_action ((Source.Families.fits A).trans A.size))

def compact : s.families.Duality (s.global sig (s.count Laws χ)) where
  pair := (s.compactData Laws χ).pair
  balanced := (s.compactData Laws χ).balanced
  perfect := (s.compactData Laws χ).perfect
  transpose := by
    intro z y
    let C := s.compactData Laws χ
    refine (C.transpose (fun v => ⟨(z v).val,trivial⟩) y).trans ?_
    apply iff_of_eq
    apply congrArg (· = (0 : RationalCircle))
    apply Finset.sum_congr rfl
    intro v _
    change ((s.tateData Laws χ (Source.Families.fits A)).t v).pair
      (s.families.localClass s.continuous v (z v))
      ((s.source.Y A.W).res (s.atPlace v) (s.continuous v) y) =
      (s.pairing Laws χ A.W v).pair (s.families.localClass s.continuous v (z v))
      ((s.source.Y A.W).res (s.atPlace v) (s.continuous v) y)
    rw [s.pairing_eq Laws χ (Source.Families.fits A)]

theorem reciprocity : (s.patch B sig (s.count Laws χ)).Reciprocity := by
  intro x y
  have h := Standard.CompactLaw.reciprocity _ _ _ _ _ _ _ _ (s.compactData Laws χ) x y
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
  change (s.pairing Laws χ A.W v).pair
      ((s.source.T A.W).res (s.atPlace v) (s.continuous v) x)
      ((s.source.Y A.W).res (s.atPlace v) (s.continuous v) y) = _
  erw [s.pairing_eq Laws χ (Source.Families.fits A) v]

#print axioms compact
#print axioms reciprocity
end NewProof.Selmer.Triples.Setup.FixedSeed.State
