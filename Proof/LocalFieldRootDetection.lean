module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactActualRootDetection
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.Topology.Algebra.Ring.Compact

@[expose] public section


noncomputable section

namespace LiftingAudit.LocalFieldRootDetection

open Matrix Set Topology IsLocalRing IsDiscreteValuationRing
open ElementaryRootConjugation ElementaryDualRootDetection ElementaryRootSeedTests
open ElementaryRootJointTests CompactActualRootDetection
open scoped ENat

section CompactDVR

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]

/-- The maximal-ideal powers form the given topology of a compact
Hausdorff topological DVR. The shrinking uses compactness and the
algebraic intersection of the powers. -/
theorem maximalIdeal_isAdic : IsAdic (maximalIdeal R) := by
  classical
  refine isAdic_iff.mpr ⟨isOpen_maximalIdeal_pow R, fun U hU => ?_⟩
  obtain ⟨V, hVU, hV, h0V⟩ := mem_nhds_iff.mp hU
  let W (n : ℕ) : Set R := ((maximalIdeal R ^ n : Ideal R) : Set R)ᶜ
  have hW (n : ℕ) : IsOpen (W n) :=
    ((maximalIdeal R ^ n).toAddSubgroup.isClosed_of_isOpen (isOpen_maximalIdeal_pow R n)).isOpen_compl
  have hcover : Vᶜ ⊆ ⋃ n, W n := by
    intro x hx
    by_contra h
    have hxall : x ∈ ⨅ n : ℕ, maximalIdeal R ^ n :=
      Ideal.mem_iInf.mpr fun n => by
        by_contra hn
        exact h (mem_iUnion.mpr ⟨n, hn⟩)
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top', Ideal.mem_bot] at hxall
    exact hx (hxall ▸ h0V)
  obtain ⟨F, hF⟩ := hV.isClosed_compl.isCompact.elim_finite_subcover W hW hcover
  refine ⟨F.sup id, fun x hx => hVU ?_⟩
  by_contra h
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hF (show x ∈ Vᶜ from h))
  obtain ⟨hnF, hnx⟩ := mem_iUnion.mp hn
  exact hnx ((maximalIdeal R).pow_le_pow_right (Finset.le_sup (f := id) hnF) hx)

omit [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R] in
theorem addVal_eq_emultiplicity (x : R) {π : R} (hπ : Irreducible π) :
    addVal R x = emultiplicity π x := by
  rw [addVal, multiplicity_addValuation_apply]
  exact emultiplicity_eq_of_associated_left
    (associated_of_irreducible R hπ (Classical.choose_spec (exists_prime R)).irreducible)

end CompactDVR

section LocalField

open ValuativeRel

variable {E I : Type*} [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Fintype I] [DecidableEq I]

local notation "T" => traceZero I (𝒪[E])

/-- The finite-frame valuation bound on the actual valuation ring of a
characteristic-zero nonarchimedean local field, with its intrinsic
normalized additive valuation. -/
theorem localField_finite_uniform_root_detection {a b : I} (hab : a ≠ b)
    {π : 𝒪[E]} (hπ : Irreducible π) :
    ∃ (A : Finset (SpecialLinearGroup I (𝒪[E]))) (B : ℕ),
      ∀ (X : T) (ℓ : T →ₗ[𝒪[E]] 𝒪[E]),
        (¬ ∃ Y : T, π • Y = X) →
        (¬ ∃ q : T →ₗ[𝒪[E]] 𝒪[E], π • q = ℓ) →
        ∃ g ∈ A,
          addVal (𝒪[E]) ((conjugateMatrix g (manuscriptPrimalSeed a b) * X.1).trace) ≤ B ∧
          addVal (𝒪[E]) (ℓ (conjugateRoot hab g)) ≤ B := by
  let : T2Space E := IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx => by
    refine ⟨{z | valuation E z < valuation E x}, ?_, by simp⟩
    exact (IsValuativeTopology.hasBasis_nhds_zero' E).mem_iff.mpr
      ⟨valuation E x, by simpa using hx, Set.Subset.rfl⟩
  let : T2Space (𝒪[E]) := inferInstanceAs (T2Space {x : E // valuation E x ≤ 1})
  have hAdic : IsAdic (Ideal.span {π} : Ideal (𝒪[E])) :=
    (irreducible_iff_uniformizer π).mp hπ ▸ maximalIdeal_isAdic (𝒪[E])
  obtain ⟨A, B, hA⟩ := finite_uniform_root_valuation_bound hab hπ.ne_zero hAdic
  refine ⟨A, B, fun X ℓ hX hℓ => ?_⟩
  obtain ⟨g, hg, h₁, h₂⟩ := hA X ℓ hX hℓ
  exact ⟨g, hg, by simpa only [addVal_eq_emultiplicity _ _ hπ] using h₁,
    by simpa only [addVal_eq_emultiplicity _ _ hπ] using h₂⟩

end LocalField

#print axioms maximalIdeal_isAdic
#print axioms addVal_eq_emultiplicity
#print axioms localField_finite_uniform_root_detection

end LiftingAudit.LocalFieldRootDetection
