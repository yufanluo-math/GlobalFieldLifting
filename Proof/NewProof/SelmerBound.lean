module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.SelmerCoordinates
public import NewProof.SelmerDetect

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compact cohomology estimates in Lemma 10.2

Both the H¹ annihilator and stability of H⁰ follow from rational
vanishing and finite generation, independently of the finite quotients
in which primes will be chosen.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit

variable {R Γ I : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  [Fintype I] [DecidableEq I] {π : R} {b c : ℕ}
  {ρ : Γ →* GL I R}

/-- The estimate is simultaneous over all coefficient widths and
all choices of finite coordinates. -/
structure CompactBound (ρ : Γ →* GL I R) (π : R) (b : ℕ) : Prop where
  pos : 1 ≤ b
  killed : ∀ j, ∀ A : Action R Γ, Coordinates A ρ π j → ∀ x : A.H1, π ^ b • x = 0
  stable : ∀ i ≥ b, ∀ j ≥ b, ∀ A B : Action R Γ,
    Coordinates A ρ π i → Coordinates B ρ π j → len R A.H0 = len R B.H0

lemma CompactBound.mono (h : CompactBound ρ π b) (le : b ≤ c) : CompactBound ρ π c where
  pos := h.pos.trans le
  killed := by
    intro j A model x
    rw [show c = c-b+b by omega,pow_add,mul_smul,h.killed j A model,smul_zero]
  stable i hi j hj := h.stable i (le.trans hi) j (le.trans hj)

/-- Compare invariant groups for the two surjections onto the same
finite quotient. -/
lemma same_H0 {G J X : Type} [Group G] [Group J] [TopologicalSpace G]
    [AddCommGroup X] [Module R X] {q : G →* J} {r : Γ →* J}
    (hq : IsLocallyConstant (q : G → J)) (hr : IsLocallyConstant (r : Γ → J))
    (sq : Function.Surjective q) (sr : Function.Surjective r)
    (σ : J →* (X ≃ₗ[R] X)) :
    len R (inflated q hq σ).H0 = len R (inflated r hr σ).H0 := by
  have eq : ((inflated q hq σ).H0 : Submodule R X) = (inflated r hr σ).H0 := by
    ext x
    refine ((inflated q hq σ).invariant_iff x).trans (Iff.trans ?_ ((inflated r hr σ).invariant_iff x).symm)
    change (∀ g, σ (q g) x = x) ↔ ∀ t, σ (r t) x = x
    constructor
    · intro h t
      obtain ⟨g,e⟩ := sq (r t)
      rw [← e]
      exact h g
    · intro h g
      obtain ⟨t,e⟩ := sr (q g)
      rw [← e]
      exact h t
  exact congrArg (fun M : Submodule R X => len R M) eq

variable [IsTopologicalGroup Γ] [T2Space Γ] [CompactSpace Γ]
  [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] {E : Type} [Field E] [Algebra R E] [IsFractionRing R E]
  [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]

/-- No cohomology statement over a finite ring is an input here. -/
theorem compact_bound {U : Type} [Fintype U] [DecidableEq U] (hπ : Irreducible π)
    (adic : IsAdic (Ideal.span {π} : Ideal R))
    (hρ : Continuous ρ) (g : U → Γ) (hg : (Subgroup.closure (Set.range g)).topologicalClosure = ⊤)
    (hE : Continuous (algebraMap R E))
    (fix : ∀ x ∈ Diagonal.Fixed (fun s => (ρ s).val) E, x = 0)
    (rat : ∀ f : Γ → Matrix I Unit E, Continuous f → f 1 = 0 →
      (∀ s t, f (s*t) = f s + (GeneralLinearGroup.map (algebraMap R E) (ρ s)).val * f t) →
      ∃ v : I → E, ∀ s, f s =
        matrixCoboundaryFunction ((GeneralLinearGroup.map (algebraMap R E)).comp ρ) v s) :
    ∃ b, CompactBound ρ π b := by
  obtain ⟨b,hb⟩ := exists_uniform_matrix_cocycle_bound ρ hρ g hg π hπ hE rat
  obtain ⟨c,_,hc⟩ := Diagonal.uniform_fixed_and_length π hπ (fun s => (ρ s).val) fix
  refine ⟨b+c+1,?_,?_,?_⟩
  · omega
  · intro j A C x
    obtain ⟨f,rfl⟩ := A.d.range.mkQ_surjective x
    let _ : DiscreteTopology (Coeff π j) :=
      QuotientAddGroup.discreteTopology (N := ((Ideal.span {π})^j).toAddSubgroup)
        ((isAdic_iff.mp adic).1 j)
    have cont : Continuous (algebraMap R (Coeff π j)) :=
      QuotientAddGroup.continuous_mk (N := ((Ideal.span {π})^j).toAddSubgroup)
    obtain ⟨v,hv⟩ := hb cont (C.col f) (C.col_lc f).continuous (C.col_one f) (C.col_mul f)
    change π ^ (b+c+1) • A.cl f = 0
    rw [show b+c+1 = c+1+b by omega, pow_add,mul_smul,C.cobound f b v hv,smul_zero]
  · intro i hi j hj A B C D
    unfold len
    rw [C.fixedEquiv.length_eq,D.fixedEquiv.length_eq]
    exact congrArg ENat.toNat ((hc i (by omega)).trans (hc j (by omega)).symm)

#print axioms compact_bound
#print axioms same_H0
end NewProof.Selmer
