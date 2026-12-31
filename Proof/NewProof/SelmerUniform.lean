module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.SelmerActions

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Lemma 10.2 for the two actions on the compact group of triples

Input J is the joint residual image on a compact source. There is no
finite-generation, rational cohomology or uniformity hypothesis.
-/

noncomputable section
namespace NewProof.Selmer.Triples
open Matrix LiftingAudit IsLocalRing Diagonal
variable {R E D n : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Group D] [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime] {π : R}
  [Algebra ℤ_[p] R] (δ : D →* Rˣ) (J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ))
  (i : n)

/-- The matrix of the adjoint action on the trace-zero lattice. -/
abbrev primal : ↥(group δ J) →* GL (Idx i) R :=
  (integralTraceZeroMatrixAction i).comp (mat δ J)

/-- The scalar by which the cyclotomic coordinate twists the dual. -/
abbrev multiplier : ↥(group δ J) →* Rˣ :=
  (Units.map (algebraMap ℤ_[p] R)).comp (cyc δ J)

/-- The contragredient twisted by the cyclotomic coordinate. -/
abbrev dual : ↥(group δ J) →* GL (Idx i) R :=
  twist (multiplier δ J) ((action i).comp (mat δ J))

lemma dual_apply (g : ↥(group δ J)) (x : Idx i → R) (z : principalTraceZero n R) :
    dualEquiv i ((dual δ J i g).val *ᵥ x) z =
      algebraMap ℤ_[p] R (cyc δ J g).val *
      dualEquiv i x (traceZeroConjugation (mat δ J g)⁻¹ z) :=
  twisted_dual i _ _ _ _ _

variable [TopologicalSpace R] [TopologicalSpace D] [IsTopologicalRing R]

omit [Algebra ℤ_[p] R] in
lemma primal_continuous : Continuous (primal δ J i) :=
  (integralTraceZeroMatrixAction_continuous i).comp (mat_continuous δ J)

lemma dual_continuous (hp : Continuous (algebraMap ℤ_[p] R)) : Continuous (dual δ J i) :=
  twist_continuous ((Units.continuous_map hp).comp (cyc_continuous δ J))
    ((continuous_action i).comp (mat_continuous δ J))

variable [Field E] [CharZero E] [Algebra R E] [IsFractionRing R E]

def primalModel (hπ : Irreducible π) :
    OnPrincipal ((GeneralLinearGroup.map (algebraMap R E)).comp (primal δ J i)) π i where
  u := core δ J hπ
  continuous := core_continuous δ J hπ
  normal := normal δ J hπ
  change := rationalEquiv i
  equiv := by
    intro a x
    change rationalEquiv i ((GeneralLinearGroup.map (algebraMap R E)
      (integralTraceZeroMatrixAction i a.val)).val *ᵥ x) = _
    rw [integralTraceZeroMatrixAction_map]
    exact rational_equiv_action i _ x

def dualModel (hπ : Irreducible π) :
    OnPrincipal ((GeneralLinearGroup.map (algebraMap R E)).comp (dual δ J i)) π i where
  u := core δ J hπ
  continuous := core_continuous δ J hπ
  normal := normal δ J hπ
  change := LinearEquiv.refl E _
  equiv := by
    intro a x
    have hm : multiplier δ J (core δ J hπ a) = 1 :=
      map_one (Units.map (algebraMap ℤ_[p] R).toMonoidHom)
    change (GeneralLinearGroup.map (algebraMap R E) (GeneralLinearGroup.scalar (Idx i)
      (multiplier δ J (core δ J hπ a)) * action i a.val)).val *ᵥ x = _
    rw [hm,map_one,one_mul,action_map]
    rfl

variable [T2Space R] [CompactSpace R] [CharZero R]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
  [DiscreteTopology D] [Finite D] [Finite (ResidueField R)] [CharP (ResidueField R) p]
  [Algebra.IsAlgebraic ℤ_[p] R]

theorem lemma_10_2 (hπ : Irreducible π) (ha : IsAdic (Ideal.span {π} : Ideal R))
    (hinj : Function.Injective (algebraMap ℤ_[p] R)) (hp : Continuous (algebraMap ℤ_[p] R))
    (hE : Continuous (algebraMap R E))
    {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (P : G →* GL n (ResidueField R)) (d : G →* D) (u : G →* ℤ_[p]ˣ)
    (hP : IsLocallyConstant (P : G → GL n (ResidueField R)))
    (hd : Continuous d) (hu : Continuous u) (eq : J = (P.prod (d.prod u)).range) :
    ∃ b, CompactBound (primal δ J i) π b ∧ CompactBound (dual δ J i) π b := by
  classical
  have ad : IsAdic (maximalIdeal R) := by rwa [hπ.maximalIdeal_eq]
  have : CompactSpace ↥(group δ J) := compact δ J ad P d u hP hd hu eq
  obtain ⟨s,hs⟩ := generators δ J ad i
  let g : ↥s → ↥(group δ J) := Subtype.val
  have hg : (Subgroup.closure (Set.range g)).topologicalClosure = ⊤ := by
    have e : Set.range g = (s : Set ↥(group δ J)) :=
      Set.ext (fun x => ⟨by rintro ⟨y,rfl⟩; exact y.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩)
    rwa [e]
  obtain ⟨a,ha'⟩ := bound_of_principal p hπ ha hinj hp hE (primal δ J i)
    (primal_continuous δ J i) g hg (primalModel δ J i hπ)
  obtain ⟨c,hc'⟩ := bound_of_principal p hπ ha hinj hp hE (dual δ J i)
    (dual_continuous δ J i hp) g hg (dualModel δ J i hπ)
  exact ⟨max a c,ha'.mono (le_max_left _ _),hc'.mono (le_max_right _ _)⟩

#print axioms dual_apply
#print axioms lemma_10_2
end NewProof.Selmer.Triples
