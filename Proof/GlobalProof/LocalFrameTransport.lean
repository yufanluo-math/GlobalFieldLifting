module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import GlobalProof.LocalFrameComparison

@[expose] public section


/-!
# Tame and unramified data on the actual decomposition subgroup

The proof keeps the wild subgroup itself and applies to locally constant
maps defined only on that subgroup.
-/
noncomputable section
namespace GlobalProof.FF.LocalComparison
open ValuativeRel GroundTheory.LocalField NewProof.Local
variable {K : Type} [Field K] {a : Point K} {F E : Type}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [Algebra F E] [IsSepClosure F E] (C : LocalComparison a F E)
    (hI : ∀ g, C.e g ∈ I a ↔ g ∈ inertiaGroup F E)
    {φ τ : Gal(E/F)}

include hI in
theorem unramified (hφ : unramifiedDegree F E φ = Multiplicative.ofAdd 1) :
    NewProof.Local.Unramified (I a) (C.e φ) := by
  let : IsSepClosed E := IsSepClosure.sep_closed F
  let : CompactSpace (D a) := decomposition_compact K a.w
  let deg := (unramifiedDegree F E).comp C.e.symm.toMonoidHom
  have hker : deg.ker = I a := by
    ext g
    obtain ⟨h,rfl⟩ := C.e.surjective g
    rw [hI]
    change unramifiedDegree F E (C.e.symm (C.e h)) = 1 ↔ _
    rw [C.e.symm_apply_apply,← MonoidHom.mem_ker,ker_unramifiedDegree]
    rfl
  rw [← hker]
  apply unramified_of_degree deg (continuous_unramifiedDegree.comp C.continuous_symm)
  change unramifiedDegree F E (C.e.symm (C.e φ)) = _
  rw [C.e.symm_apply_apply,hφ]

include hI in
theorem transfer (P : Presentation (inertiaGroup F E) φ τ (norm a.v)) (hW : P.W.Normal) :
    ∃ Q : Presentation (I a) (C.e φ) (C.e τ) (norm a.v), Q.W.Normal := by
  let W := P.W.map C.e.toMonoidHom
  have hw : W ≤ I a := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hI x).mpr (P.wild hx)
  refine ⟨⟨W,hw,?_,?_,?_,?_⟩,hW.map C.e.toMonoidHom C.e.surjective⟩
  · intro U _ A hA x
    let j := P.W.equivMapOfInjective C.e.toMonoidHom C.e.injective
    have hc : Continuous j := (C.he.comp continuous_subtype_val).subtype_mk _
    obtain ⟨y,rfl⟩ := j.surjective x
    exact P.primary (A.comp j.toMonoidHom) (hA.comp_continuous hc) y
  · let Z := Subgroup.closure (insert (C.e τ) (W : Set (D a)))
    have ht : τ ∈ inertiaGroup F E := P.tame ▸
      (Subgroup.closure _).le_topologicalClosure
        (Subgroup.subset_closure (Set.mem_insert τ (P.W : Set Gal(E/F))))
    apply le_antisymm
    · apply Subgroup.topologicalClosure_minimal _ _ (inertia_closed K a.w)
      rw [Subgroup.closure_le]
      rintro g (rfl|hg)
      · exact (hI τ).mpr ht
      exact hw hg
    · have he : inertiaGroup F E ≤ Z.topologicalClosure.comap C.e.toMonoidHom := by
        rw [← P.tame]
        apply Subgroup.topologicalClosure_minimal _ _
          (Z.isClosed_topologicalClosure.preimage C.he)
        rw [Subgroup.closure_le]
        intro x hx
        apply Z.le_topologicalClosure
        apply Subgroup.subset_closure
        rcases hx with (rfl | h)
        · exact Set.mem_insert _ _
        exact Set.mem_insert_of_mem _ ⟨x,h,rfl⟩
      intro g hg
      obtain ⟨x,rfl⟩ := C.e.surjective g
      exact he ((hI x).mp hg)
  · refine ⟨_,P.relation,?_⟩
    simp only [MulEquiv.coe_toMonoidHom,map_mul,map_div,map_inv,map_pow]
  · intro U _ _ X Y h
    obtain ⟨A,hA,hw,hx,hy⟩ := P.realize X Y h
    refine ⟨A.comp C.e.symm.toMonoidHom,hA.comp_continuous C.continuous_symm,?_,?_,?_⟩
    · rintro _ ⟨x,hx',rfl⟩
      change A (C.e.symm (C.e x)) = 1
      rw [C.e.symm_apply_apply]
      exact hw hx'
    · change A (C.e.symm (C.e φ)) = X
      rw [C.e.symm_apply_apply,hx]
    · change A (C.e.symm (C.e τ)) = Y
      rw [C.e.symm_apply_apply,hy]

#print axioms unramified
#print axioms transfer
end GlobalProof.FF.LocalComparison
end
