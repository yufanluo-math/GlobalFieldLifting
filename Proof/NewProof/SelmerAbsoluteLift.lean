module

public import NewProof.SelmerAutomatic
public import NewProof.SelmerInitial

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The fixed-support conclusion on the absolute group

All enlarged quotients and charts are constructed from the initial
seed. We retain the final system, the cardinality bound, and the
agreement with the seed through precision N-W+1.
-/

noncomputable section
namespace NewProof.Selmer.Triples.Setup.FixedSeed
open Matrix LiftingAudit IsLocalRing NewProof.Window
open scoped NewProof.Window
set_option maxRecDepth 9500
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 65000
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
  {B : X.Arithmetic S₀ F.data.seed.u} {sig : Signature S₀ kind}
  (C : F.Cohomology a₀ B sig)
  [CompactSpace Γ] [CharP (ResidueField R) p] [IsAdicComplete (principalAdicIdeal π) R] [Finite D]

theorem lift (t : C.Tate) (depth : A.tameDepth ≤ a₀)
    (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1)) (s : F.State kind a₀) :
    ∃ s' : F.State kind a₀, s.S ⊆ s'.S ∧
      (s'.S.card - s.S.card) * (A.W - 2*A.C) + len R (C.patch s').Y ≤ len R (C.patch s).Y ∧
      ∃ ρ : Γ →* GL n R, Continuous ρ ∧ X.Supported s'.S ρ ∧
        (∀ g, GeneralLinearGroup.det (ρ g) = δ (F.data.seed.d g)) ∧
        (∀ g, GeneralLinearGroup.map (residue R) (ρ g) = F.residual g) ∧
        (∀ j, ∀ hj : j + (A.W-1) ≤ A.N, ∀ g,
          GeneralLinearGroup.map (principalAdicMk π j) (ρ g) =
            red π (show j ≤ A.N by omega) (F.data.seed.P g)) ∧
        ∀ (v : s'.S) j, ∃ σ ∈ (s'.chart v v.property).family.members, ∀ x,
          GeneralLinearGroup.map (principalAdicMk π j)
            (ρ (s'.frame v * X.loc v x * (s'.frame v)⁻¹)) =
          GeneralLinearGroup.map (principalAdicMk π j) (σ x) := by
  obtain ⟨b,sub,bound,ρ,hρ,det,res,hred,mark⟩ := integral (H := fun x : F.State kind a₀ => x.group)
    C.patch C.realization prec (C.can_enlarge t depth) s
  refine ⟨b,sub,bound,ρ.comp (X.proj b.S),hρ.comp (X.quotient b.S).continuous,?_,
    fun g => det (X.proj b.S g),fun g => res (X.proj b.S g),
    fun j hj g => hred j hj (X.proj b.S g),mark⟩
  intro v hv x hx
  rw [MonoidHom.comp_apply,X.kill b.S v hv x hx,map_one]

theorem from_initial (t : C.Tate) (depth : A.tameDepth ≤ a₀)
    (prec : max (2*A.W-1) a₀ ≤ A.N - (A.W-1))
    (charts : ∀ v ∈ S₀, F.Chart kind a₀ v) :
    ∃ S : Finset Place, S₀ ⊆ S ∧
      (S.card - S₀.card) * (A.W - 2*A.C) ≤ len R (C.patch (State.initial charts)).Y ∧
      ∃ ρ : Γ →* GL n R, Continuous ρ ∧ X.Supported S ρ ∧
        (∀ g, GeneralLinearGroup.det (ρ g) = δ (F.data.seed.d g)) ∧
        (∀ g, GeneralLinearGroup.map (residue R) (ρ g) = F.residual g) := by
  obtain ⟨s,sub,bound,ρ,hρ,un,det,res,_⟩ := lift C t depth prec (State.initial charts)
  exact ⟨s.S,sub,(Nat.le_add_right _ _).trans bound,ρ,hρ,un,det,res⟩

#print axioms lift
#print axioms from_initial
end NewProof.Selmer.Triples.Setup.FixedSeed
