module

public import GlobalProof.Finiteness

@[expose] public section


/-!
# Simultaneous approximation on a compact family of prolongations

For locally constant target values, a finite set of tests suffices to
separate any two valuation rings that receive different targets. Adjoining
the tests and the target values reduces the problem to weak approximation
on a finite extension of the given function field.
-/
noncomputable section
namespace GlobalProof.FF.Quad
open GroundTheory.FunctionField
open scoped Topology

variable {J : Type} [TopologicalSpace J] [CompactSpace J]
  {L : Type} [Field L]

private theorem tests (u : J → ValuationSubring L)
    (hu : ∀ j, u j ≠ ⊤) (hl : ∀ x : L, IsLocallyConstant (fun j => x ∈ u j))
    (y : J → L) (hy : IsLocallyConstant y) (hf : Function.FactorsThrough y u) :
    ∃ T : Finset L, (∀ j, ∃ x ∈ T, x ∉ u j) ∧
      ∀ i j, (∀ x ∈ T, x ∈ u i ↔ x ∈ u j) → y i = y j := by
  classical
  let U (x : L) : Set J := {j | x ∉ u j}
  have hU (x : L) : IsOpen (U x) := by
    apply isOpen_iff_mem_nhds.mpr
    intro j hj
    filter_upwards [(hl x).eventually_eq j] with i hi
    exact fun h => hj (hi ▸ h)
  have hcov : (Set.univ : Set J) ⊆ ⋃ x, U x := by
    intro j _
    apply Set.mem_iUnion.mpr
    by_contra! hn
    apply hu j
    exact top_unique (fun x _ => by_contra (hn x))
  obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover U hU hcov
  let V (x : L) : Set (J × J) := {a | (x ∈ u a.1 ↔ x ∈ u a.2) → y a.1 = y a.2}
  have hV (x : L) : IsOpen (V x) := by
    apply isOpen_iff_mem_nhds.mpr
    intro a ha
    filter_upwards [((hl x).comp_continuous (continuous_fst (X := J) (Y := J))).eventually_eq a,
      ((hl x).comp_continuous continuous_snd).eventually_eq a,
      (hy.comp_continuous continuous_fst).eventually_eq a,
      (hy.comp_continuous continuous_snd).eventually_eq a] with b h₁ h₂ h₃ h₄
    change (x ∈ u b.1 ↔ x ∈ u b.2) → y b.1 = y b.2
    simp only [Function.comp_apply] at h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄]
    exact ha
  have hcover : (Set.univ : Set (J × J)) ⊆ ⋃ x, V x := by
    intro a _
    apply Set.mem_iUnion.mpr
    by_cases he : y a.1 = y a.2
    · exact ⟨0,fun _ => he⟩
    have hne : u a.1 ≠ u a.2 := fun e => he (hf e)
    by_contra! hn
    exact hne (ValuationSubring.ext _ _ fun x => by_contra fun h =>
      hn x (fun h' => (h h').elim))
  obtain ⟨B,hB⟩ := isCompact_univ.elim_finite_subcover V hV hcover
  refine ⟨A ∪ B,?_,?_⟩
  · intro j
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hA (Set.mem_univ j))
    obtain ⟨hx',h⟩ := Set.mem_iUnion.mp hx
    exact ⟨x,Finset.mem_union.mpr (Or.inl hx'),h⟩
  · intro i j h
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (hB (Set.mem_univ (i,j)))
    obtain ⟨hx',he⟩ := Set.mem_iUnion.mp hx
    exact he (h x (Finset.mem_union.mpr (Or.inr hx')))

variable (F : Type) [Field F] [Finite F]
  {K : Type} [Field K] [Algebra (RatFunc F) K] [FunctionField F K]
include F

omit [TopologicalSpace J] [CompactSpace J] in
private theorem approximate (v : J → FinPrime K) (hv : (Set.range v).Finite)
    (y : J → K) (hn : ∀ j, y j ≠ 0) (hf : Function.FactorsThrough y v) :
    ∃ b : K, ∀ j, (b / y j - 1) ∈ (v j).val.nonunits := by
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  let : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsFunctionField F K := functionField_model F
  let W : J → Place F K := fun j => intrinsicPrime F (v j)
  have hw : (Set.range W).Finite := by
    rw [show W = intrinsicPrime F ∘ v from rfl, Set.range_comp]
    exact hv.image _
  have through : Function.FactorsThrough y W := by
    intro i j he
    exact hf (Subtype.ext (congrArg (fun a : Place F K => a.ring) he))
  obtain ⟨f,he⟩ := (Function.factorsThrough_iff y).mp through
  obtain ⟨b,hb⟩ := Place.exists_approx hw.toFinset f (fun w => w.ord (f w) + 1)
  refine ⟨b,fun j => ?_⟩
  have h₀ := hb (W j) (hw.mem_toFinset.mpr ⟨j,rfl⟩)
  have e : f (W j) = y j := congrFun he.symm j
  rw [e] at h₀
  have h₁ : (W j).valuation (b - y j) < (W j).valuation (y j) := by
    apply h₀.trans_lt
    rw [(W j).valuation_eq_exp_neg_ord (hn j),WithZero.exp_lt_exp]
    omega
  change (b / y j - 1) ∈ (W j).ring.nonunits
  rw [ValuationSubring.mem_nonunits_iff, ← (W j).valuation_lt_one_iff,
      show b / y j - 1 = (b - y j) / y j from by rw [sub_div,div_self (hn j)],
      Valuation.map_div, div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hn j)))]
  exact h₁

omit [Finite F] in
private theorem functionField_tower (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E]
    [Algebra (RatFunc F) E] [IsScalarTower (RatFunc F) K E] : FunctionField F E :=
  Module.Finite.trans K E

theorem approximate_family [Algebra K L] [Algebra.IsIntegral K L]
    (u : J → ValuationSubring L)
    (hu : ∀ j, u j ≠ ⊤) (hl : ∀ x : L, IsLocallyConstant (fun j => x ∈ u j))
    (y : J → L) (hy : IsLocallyConstant y) (hn : ∀ j, y j ≠ 0)
    (hf : Function.FactorsThrough y u) :
    ∃ b : L, ∀ j, (b / y j - 1) ∈ (u j).nonunits := by
  obtain ⟨T,ht,hs⟩ := tests u hu hl y hy hf
  let A := (T : Set L) ∪ Set.range y
  have hA : A.Finite := T.finite_toSet.union (⟨y,hy⟩ : LocallyConstant J L).range_finite
  let E := IntermediateField.adjoin K A
  let : Finite A := hA
  let : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let : Algebra (RatFunc F) E := ((algebraMap K E).comp (algebraMap (RatFunc F) K)).toAlgebra
  let : IsScalarTower (RatFunc F) K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FunctionField F E := functionField_tower F (K := K) E
  let z (j : J) : E := ⟨y j,IntermediateField.subset_adjoin K A (Or.inr ⟨j,rfl⟩)⟩
  let test (x : T) : E := ⟨x.val,IntermediateField.subset_adjoin K A (Or.inl x.property)⟩
  let w (j : J) := (u j).comap E.val.toRingHom
  have witness (j : J) : ∃ x : T, test x ∉ w j := by
    obtain ⟨x,hx,he⟩ := ht j
    exact ⟨⟨x,hx⟩,he⟩
  let v (j : J) : FinPrime E := ⟨w j,by
    obtain ⟨x,hx⟩ := witness j
    exact fun h => hx (h ▸ ValuationSubring.mem_top _)⟩
  have hv : (Set.range v).Finite := by
    refine (Set.finite_iUnion (fun x : T => finite_poles F (test x))).subset ?_
    rintro _ ⟨j,rfl⟩
    exact Set.mem_iUnion.mpr (witness j)
  have hz (j : J) : z j ≠ 0 := fun he => hn j (congrArg E.val he)
  have through : Function.FactorsThrough z v := by
    intro i j he
    apply Subtype.ext
    apply hs i j
    intro x hx
    change test ⟨x,hx⟩ ∈ (v i).val ↔ test ⟨x,hx⟩ ∈ (v j).val
    rw [he]
  obtain ⟨b,hb⟩ := approximate F v hv z hz through
  refine ⟨E.val b,fun j => ?_⟩
  have h := hb j
  change (b / z j - 1) ∈ ((u j).comap E.val.toRingHom).nonunits at h
  rw [ValuationSubring.mem_nonunits_iff_or,ValuationSubring.mem_comap,map_inv₀] at h
  rw [ValuationSubring.mem_nonunits_iff_or]
  change E.val b / E.val (z j) - 1 = 0 ∨ (E.val b / E.val (z j) - 1)⁻¹ ∉ u j
  rw [← map_one E.val,← map_div₀,← map_sub]
  exact h.imp (fun e => by rw [e,map_zero]) id

#print axioms approximate_family

end GlobalProof.FF.Quad
end
