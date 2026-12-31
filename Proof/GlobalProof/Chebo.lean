module

public import GlobalProof.CheboNormal
public import GlobalProof.CheboRestrict

@[expose] public section


/-!
# From finite Chebotarev to the absolute Galois group

Compactness produces an arithmetic Frobenius on the full residue field
at each fixed prolongation. Combining this with restriction to a finite
Galois quotient uses only the qualitative finite-extension theorem of
Rosen, without assuming that a degree of the prime has been prescribed.
-/
noncomputable section
namespace GlobalProof.FF
open IsLocalRing
variable {K : Type} [Field K] (F : Type) [Field F] [Finite F]
  [Algebra (RatFunc F) K] [FunctionField F K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
include F

omit [Finite F] in
private theorem tower (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra (RatFunc F) L] [IsScalarTower (RatFunc F) K L] : FunctionField F L :=
  Module.Finite.trans K L

private theorem restricted_residue (a : Point K) (E : IntermediateField K Ω)
    [FiniteDimensional K E] : Finite (ResidueField (a.w.comap (algebraMap E Ω))) := by
  let w := a.w.comap (algebraMap E Ω)
  have hn : w ≠ ⊤ := by
    intro h
    apply a.v.property
    rw [← a.liesOver,IsScalarTower.algebraMap_eq K E Ω,← ValuationSubring.comap_comap]
    exact top_unique (fun x _ => (show algebraMap K E x ∈ w by rw [h]; trivial))
  let : Algebra (RatFunc F) E :=
    ((algebraMap K E).comp (algebraMap (RatFunc F) K)).toAlgebra
  let : IsScalarTower (RatFunc F) K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FunctionField F E := tower F (K:=K) E
  exact GlobalProof.finite_residue F (K:=E) ⟨w,hn⟩

/-- Every fixed prolongation admits an arithmetic Frobenius. This
statement makes no appeal to Chebotarev or to a local presentation. -/
theorem arithmetic_frobenius (a : Point K) : ∃ y : D a, ArithmeticFrobenius a y := by
  let : CompactSpace Γ := ag_compact K
  let : Finite (ResidueField a.v.val) := GlobalProof.finite_residue F a.v
  let C (x : Ω) : Set Γ := {g | (g x ∈ a.w ↔ x ∈ a.w) ∧
    (x ∈ a.w → g x - x ^ norm a.v ∈ a.w.nonunits)}
  have closed (x : Ω) : IsClosed (C x) := by
    apply isClosed_iff_frequently.mpr
    intro g h
    obtain ⟨f,hf,e⟩ := (h.and_eventually ((gal_eval_lc K x).eventually_eq g)).exists
    change f x = g x at e
    change (g x ∈ a.w ↔ x ∈ a.w) ∧ (x ∈ a.w → g x - x ^ norm a.v ∈ a.w.nonunits)
    rw [← e]
    exact hf
  by_contra hnone
  have empty : (Set.univ ∩ ⋂ x, C x : Set Γ) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro g hg
    have conditions (x : Ω) : g ∈ C x := Set.mem_iInter.mp hg.2 x
    let d : D a := ⟨g,Chebo.stabilizes (fun x => (conditions x).1)⟩
    apply hnone
    refine ⟨d,fun r => ?_⟩
    obtain ⟨x,rfl⟩ := residue_surjective r
    rw [← ResidueField.residue_smul,← map_pow,← sub_eq_zero,← map_sub,residue_eq_zero_iff]
    exact ValuationSubring.coe_mem_nonunits_iff.mp ((conditions x.val).2 x.property)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subfamily_closed C closed empty
  let B := IntermediateField.adjoin K (s : Set Ω)
  let : Finite (s : Set Ω) := s.finite_toSet.to_subtype
  let : FiniteDimensional K B :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let E := IntermediateField.normalClosure K B Ω
  let w := a.w.comap (algebraMap E Ω)
  have hw : w.comap (algebraMap K E) = a.v.val := by
    rw [show w = _ from rfl,ValuationSubring.comap_comap,
      ← IsScalarTower.algebraMap_eq K E Ω,a.liesOver]
  let : Finite (ResidueField w) := restricted_residue F a E
  obtain ⟨g,hg,act⟩ := Chebo.normal_frobenius hw
  obtain ⟨f,hf⟩ := AlgEquiv.restrictNormalHom_surjective Ω g
  have ok : f ∈ (Set.univ ∩ ⋂ x ∈ s, C x : Set Γ) := by
    refine ⟨Set.mem_univ _,Set.mem_iInter.mpr (fun x => Set.mem_iInter.mpr (fun hx => ?_))⟩
    let z : E := ⟨x,IntermediateField.le_normalClosure B
      (IntermediateField.subset_adjoin K (s : Set Ω) hx)⟩
    have h : algebraMap E Ω (g z) = f x := by
      rw [← hf]
      exact AlgEquiv.restrictNormal_commutes f E z
    change (f x ∈ a.w ↔ x ∈ a.w) ∧ (x ∈ a.w → f x - x ^ norm a.v ∈ a.w.nonunits)
    rw [← h]
    refine ⟨hg z,fun hx' => ?_⟩
    have tiny := (Prolong.small_comap (w:=a.w) (algebraMap E Ω) _).mp (act z hx')
    rw [map_sub,map_pow] at tiny
    exact tiny
  rw [hs] at ok
  exact ok

/-- The only literature input is finite-extension Chebotarev. -/
theorem frobeniusClasses (C : Rosen913A K) : FrobeniusClasses K :=
  Chebo.classes F C (arithmetic_frobenius F)

#print axioms arithmetic_frobenius
#print axioms frobeniusClasses
end GlobalProof.FF
end
