module

public import NewProof.SelmerFreeze
public import NewProof.SelmerDuality

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The integral conclusion following finite descent

This combines the two actual Selmer systems, prime selection, change
of quotient, duality and the fixed-support construction. All local
conditions in the count and all changes in the lifting induction come
from one system of integral families of Section 9 at each support.
-/
noncomputable section
namespace NewProof.Selmer.Triples.Setup
open Matrix LiftingAudit IsLocalRing NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type}
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]
  [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]
  {a₀ : ℕ}

namespace Patch

/-- The compact pairing and the identification with the particular
lattice reduction used in the cardinality calculation. -/
structure Realization (M : A.Patch G L) (a₀ : ℕ) where
  families : M.P.Families (L := fun v : M.S => L v) (fun v => M.loc v) a₀
  aligned : M.data.Z = families.lattices (fun v => M.cont v) M.data.finiteT
  duality : families.Duality M.data
  reciprocity : M.Reciprocity

abbrev residual (M : A.Patch G L) : G →* GL n (ResidueField R) :=
  (GeneralLinearGroup.map (small A.target.irred M.P.seed.pos)).comp M.P.seed.P

omit [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)] in
lemma residue_of_reduction (M : A.Patch G L) (ρ : G →* GL n R)
    (reduction : ∀ j, ∀ hj : j + (A.W-1) ≤ A.N, ∀ g,
      GeneralLinearGroup.map (principalAdicMk π j) (ρ g) =
        red π (show j ≤ A.N by omega) (M.P.seed.P g)) (g : G) :
    GeneralLinearGroup.map (residue R) (ρ g) = M.residual g := by
  have le : 1+(A.W-1) ≤ A.N := by have := A.size; have := A.target.width; omega
  rw [← small_matrix A.target.irred (show 0 < 1 by decide) (ρ g),reduction 1 le g]
  apply GeneralLinearGroup.ext
  intro x y
  change small A.target.irred (show 0 < 1 by decide)
    (principalAdicReduce π (show 1 ≤ A.N by omega) ((M.P.seed.P g).val x y)) =
      small A.target.irred M.P.seed.pos ((M.P.seed.P g).val x y)
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective ((M.P.seed.P g).val x y)
  rw [← hz]
  rfl

end Patch

section
variable [IsAdicComplete (principalAdicIdeal π) R]
  [DecidableEq Place] [Finite D] [CharP (ResidueField R) p]
  {State : Type*} {H : State → Type} [∀ a, Group (H a)] [∀ a, TopologicalSpace (H a)]
  [∀ a, IsTopologicalGroup (H a)] (M : ∀ a, A.Patch (H a) L)
  (W : ∀ a, (M a).Realization a₀)

/-- The representation on the final quotient still agrees with the
fixed approximation at every width up to N−W+1. -/
theorem integral (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1))
    (extend : CanEnlarge M) (start : State) :
    ∃ b, (M start).S ⊆ (M b).S ∧
      ((M b).S.card - (M start).S.card) * (A.W - 2*A.C) + len R (M b).Y ≤ len R (M start).Y ∧
      ∃ ρ : H b →* GL n R, Continuous ρ ∧
        (∀ g, GeneralLinearGroup.det (ρ g) = δ ((M b).P.seed.d g)) ∧
        (∀ g, GeneralLinearGroup.map (residue R) (ρ g) = (M b).residual g) ∧
        (∀ j, ∀ hj : j + (A.W-1) ≤ A.N, ∀ g,
          GeneralLinearGroup.map (principalAdicMk π j) (ρ g) =
            red π (show j ≤ A.N by omega) ((M b).P.seed.P g)) ∧
        ∀ v j, ∃ σ ∈ ((W b).families.localFamily v).members, ∀ x,
          GeneralLinearGroup.map (principalAdicMk π j) (ρ ((M b).loc v x)) =
            GeneralLinearGroup.map (principalAdicMk π j) (σ x) := by
  obtain ⟨b,sub,killed,bound⟩ := freeze M (fun a => (W a).reciprocity) extend start
  obtain ⟨ρ,hρ,det,red,localMarks⟩ :=
    (W b).families.fixed (M b).data (W b).aligned (W b).duality prec killed
  exact ⟨b,sub,bound,ρ,hρ,det,(M b).residue_of_reduction ρ red,red,localMarks⟩

omit [IsTopologicalGroup G] in
include W in
/-- Inflate to a common source. Triviality at every specified
inertia element holds over the full integral ring. -/
theorem on_common_source (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1))
    (extend : CanEnlarge M) (start : State)
    (proj : ∀ a, G →* H a) (continuous : ∀ a, Continuous (proj a))
    (inertia : Place → Set G)
    (away : ∀ a, ∀ v ∉ (M a).S, ∀ g ∈ inertia v, proj a g = 1)
    (res : G →* GL n (ResidueField R)) (det : G →* Rˣ)
    (residual : ∀ a g, (M a).residual (proj a g) = res g)
    (fixed : ∀ a g, δ ((M a).P.seed.d (proj a g)) = det g) :
    ∃ S : Finset Place, (M start).S ⊆ S ∧
      (S.card - (M start).S.card) * (A.W - 2*A.C) ≤ len R (M start).Y ∧
      ∃ ρ : G →* GL n R, Continuous ρ ∧
        (∀ g, GeneralLinearGroup.det (ρ g) = det g) ∧
        (∀ g, GeneralLinearGroup.map (residue R) (ρ g) = res g) ∧
        ∀ v ∉ S, ∀ g ∈ inertia v, ρ g = 1 := by
  obtain ⟨b,sub,bound,ρ,hρ,det',red',_⟩ := integral M W prec extend start
  refine ⟨(M b).S,sub,(Nat.le_add_right _ _).trans bound,ρ.comp (proj b),hρ.comp (continuous b),
    fun g => (det' _).trans (fixed b g),fun g => (red' _).trans (residual b g),?_⟩
  intro v hv g hg
  rw [MonoidHom.comp_apply,away b v hv g hg,map_one]

#print axioms integral
#print axioms on_common_source
end
end NewProof.Selmer.Triples.Setup
