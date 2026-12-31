module

public import Unconditional.EulerSpan

@[expose] public section


/-!
# The degree and generators of the compositum with a finite field
-/

noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField Module
set_option maxRecDepth 14000
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)


variable {F k : Type} [Field F] [Field k] [Algebra F K] [Algebra F k]

def into_field (i : k →ₐ[F] Ω) (M : IntermediateField K Ω) (hi : ∀ y, i y ∈ M) :
    k →ₐ[F] M where
  toRingHom := i.toRingHom.codRestrict M hi
  commutes' x := Subtype.ext (i.commutes x)

theorem constants_rank [Finite k] (i : k →ₐ[F] Ω) :
    finrank K (IntermediateField.adjoin K (Set.range i)) ≤ finrank F k := by
  let E := IntermediateField.adjoin K (Set.range i)
  let f := into_field i E (fun y => IntermediateField.subset_adjoin K _ (Set.mem_range_self y))
  have hg : IntermediateField.adjoin K (Set.range f) = ⊤ := by
    apply IntermediateField.lift_injective E
    rw [IntermediateField.lift_adjoin,IntermediateField.lift_top,← Set.range_comp]
    rfl
  haveI : FiniteDimensional (IntermediateField.adjoin F {(0:k)}) k := by
    rw [IntermediateField.adjoin_zero]
    infer_instance
  have h := compositum_rank f hg 0
  rw [map_zero,IntermediateField.adjoin_zero,IntermediateField.adjoin_zero,
    IntermediateField.finrank_bot',IntermediateField.finrank_bot'] at h
  exact h

theorem compositum_data [Finite k] (L : IntermediateField K Ω)
    [FiniteDimensional K L] (i : k →ₐ[F] Ω) :
    ∃ M : IntermediateField K Ω, FiniteDimensional K M ∧
      finrank K M ≤ finrank K L * finrank F k ∧ L ≤ M ∧
      (∀ y, i y ∈ M) ∧ M = IntermediateField.adjoin K ((L : Set Ω) ∪ Set.range i) := by
  let E := IntermediateField.adjoin K (Set.range i)
  letI : Finite (Set.range i) := (Set.finite_range i).to_subtype
  haveI : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  refine ⟨L ⊔ E,inferInstance,(IntermediateField.finrank_sup_le L E).trans
    (Nat.mul_le_mul_left _ (constants_rank i)),le_sup_left,?_,?_⟩
  · exact fun y => (le_sup_right : E ≤ L ⊔ E)
      (IntermediateField.subset_adjoin K _ (Set.mem_range_self y))
  · rw [IntermediateField.adjoin_union,IntermediateField.adjoin_self]

theorem constant_generation (L M : IntermediateField K Ω) (i : k →ₐ[F] Ω)
    (h : L ≤ M) (hi : ∀ y, i y ∈ M)
    (hm : M = IntermediateField.adjoin K ((L : Set Ω) ∪ Set.range i)) :
    letI : Algebra k M := (into_field i M hi).toRingHom.toAlgebra
    IntermediateField.adjoin k (Set.range ((IntermediateField.inclusion h).restrictScalars F)) =
      ⊤ := by
  letI : Algebra k M := (into_field i M hi).toRingHom.toAlgebra
  let f := (IntermediateField.inclusion h).restrictScalars F
  let J := IntermediateField.adjoin k (Set.range f)
  let E := J.toSubfield.map M.val.toRingHom
  have hL : (L : Set Ω) ⊆ E := by
    intro x hx
    exact ⟨f ⟨x,hx⟩,IntermediateField.subset_adjoin k _ (Set.mem_range_self _),rfl⟩
  have hM : M.toSubfield ≤ E := by
    rw [hm]
    apply IntermediateField.adjoin_le_subfield
    · rintro _ ⟨x,rfl⟩
      exact hL (L.algebraMap_mem x)
    · refine Set.union_subset hL ?_
      rintro _ ⟨x,rfl⟩
      exact ⟨algebraMap k M x,J.algebraMap_mem x,rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy,hyx⟩ := hM x.property
  exact (show y = x from M.val.injective hyx) ▸ hy

theorem fixes_compositum (L M : IntermediateField K Ω) (i : k →ₐ[F] Ω)
    (hm : M = IntermediateField.adjoin K ((L : Set Ω) ∪ Set.range i))
    (g : Γ) (h : g ∈ L.fixingSubgroup) (hi : ∀ y, g (i y) = i y) : g ∈ M.fixingSubgroup := by
  rw [hm,IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  refine IntermediateField.adjoin_induction K (p:=fun z _ => g z = z) ?_ ?_ ?_ ?_ ?_ hx
  · rintro z (hz|⟨y,rfl⟩)
    · exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp h z hz
    · exact hi y
  · exact g.commutes
  · intro x y _ _ ex ey; rw [map_add,ex,ey]
  · intro x _ ex; rw [map_inv₀,ex]
  · intro x y _ _ ex ey; rw [map_mul,ex,ey]

#print axioms compositum_data
#print axioms constant_generation
#print axioms fixes_compositum

end GlobalProof.FF.EulerGrowth
end
