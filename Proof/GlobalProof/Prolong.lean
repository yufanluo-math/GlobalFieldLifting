module

public import GlobalProof.Conjugation
public import GlobalProof.ProlongFinite

@[expose] public section


/-!
# Conjugacy of prolongations to an algebraic closure

For each element of the algebraic closure the required condition on
an automorphism is closed. Finite intersections are nonempty by
`Prolong.finite_conjugacy`. Krull compactness over the possibly imperfect
base field supplies one automorphism satisfying all the conditions.
-/
noncomputable section
namespace GlobalProof.FF
open scoped Pointwise

theorem transitive (K : Type) [Field K] : Transitive K := by
  intro a b hv
  let : CompactSpace Gal(AlgebraicClosure K/K) := ag_compact K
  let C (x : AlgebraicClosure K) : Set Gal(AlgebraicClosure K/K) :=
    {g | g x ∈ b.w ↔ x ∈ a.w}
  have closed (x : AlgebraicClosure K) : IsClosed (C x) := by
    apply isClosed_iff_frequently.mpr
    intro g hg
    obtain ⟨f,hf,eq⟩ := (hg.and_eventually ((gal_eval_lc K x).eventually_eq g)).exists
    change g x ∈ b.w ↔ x ∈ a.w
    change f x = g x at eq
    rw [← eq]
    exact hf
  by_contra hnone
  have empty : (Set.univ ∩ ⋂ x, C x : Set Gal(AlgebraicClosure K/K)) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro g hg
    have eq (x : AlgebraicClosure K) : g x ∈ b.w ↔ x ∈ a.w :=
      Set.mem_iInter.mp hg.2 x
    apply hnone
    refine ⟨g,ValuationSubring.ext _ _ ?_⟩
    intro x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change g.symm x ∈ a.w ↔ x ∈ b.w
    simpa only [g.apply_symm_apply] using (eq (g.symm x)).symm
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subfamily_closed C closed empty
  have eq : a.w.comap (algebraMap K (AlgebraicClosure K)) =
      b.w.comap (algebraMap K (AlgebraicClosure K)) := by
    rw [a.liesOver,b.liesOver,hv]
  obtain ⟨g,hg⟩ := Prolong.finite_conjugacy a.w b.w eq s
  have ok : g ∈ (Set.univ ∩ ⋂ x ∈ s, C x : Set Gal(AlgebraicClosure K/K)) :=
    ⟨Set.mem_univ _, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => hg x hx⟩
  rw [hs] at ok
  exact ok

#print axioms transitive
end GlobalProof.FF
end
