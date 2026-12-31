module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.RingTheory.Valuation.RamificationGroup
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section


/-!
# The Krull topology over an imperfect ground field

An automorphism of an algebraic closure fixes the relative perfect closure
pointwise. Restriction of scalars thus presents the absolute group as the
continuous image of a compact Galois group. The decomposition group and
the inertia group are then cut out by closed conditions on single elements.
-/

noncomputable section
namespace GlobalProof
open IsLocalRing Filter
open scoped Pointwise Topology

theorem gal_eval_lc (K : Type) [Field K] {L : Type} [Field L] [Algebra K L]
    [Algebra.IsIntegral K L] (x : L) :
    IsLocallyConstant (fun g : Gal(L/K) => g x) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have ev : ∀ᶠ h : Gal(L/K) in 𝓝 1, h x = x :=
    (stabilizer_isOpen_of_isIntegral (K := K) x).mem_nhds (Subgroup.one_mem _)
  have c : Continuous (fun h : Gal(L/K) => g⁻¹ * h) :=
    continuous_const.mul continuous_id
  have t : Tendsto (fun h : Gal(L/K) => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [ContinuousAt, inv_mul_cancel] using c.continuousAt (x := g)
  filter_upwards [t.eventually ev] with h he
  change g.symm (h x) = x at he
  exact (g.symm_apply_eq).mp he

private theorem krull_restrict (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (E : IntermediateField K L) :
    Continuous (AlgEquiv.restrictScalarsHom K : Gal(L/E) →* Gal(L/K)) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨D,fd,hD⟩ := hU
  let b := Module.finBasis K D
  have ev : ∀ᶠ σ : Gal(L/E) in 𝓝 1, ∀ i, σ (b i : L) = (b i : L) := by
    exact eventually_all.mpr fun i => (gal_eval_lc E (b i : L)).eventually_eq 1
  filter_upwards [ev] with σ hσ
  apply hD
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have eq : y = ∑ i, b.repr ⟨y,hy⟩ i • (b i : L) := by
    have h := congrArg D.val (b.sum_repr ⟨y,hy⟩)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  rw [eq, map_sum]
  simp only [map_smul, AlgEquiv.restrictScalarsHom_apply, AlgEquiv.restrictScalars_apply, hσ]

theorem ag_t2 (K : Type) [Field K] : T2Space (Field.absoluteGaloisGroup K) := by
  change T2Space Gal(AlgebraicClosure K/K)
  infer_instance

theorem ag_totallyDisconnected (K : Type) [Field K] :
    TotallyDisconnectedSpace (Field.absoluteGaloisGroup K) := by
  change TotallyDisconnectedSpace Gal(AlgebraicClosure K/K)
  infer_instance

theorem ag_compact (K : Type) [Field K] :
    CompactSpace (Field.absoluteGaloisGroup K) := by
  let E := perfectClosure K (AlgebraicClosure K)
  let : IsGalois E (AlgebraicClosure K) := IsGalois.mk
  have h := isCompact_range (krull_restrict K (AlgebraicClosure K) E)
  apply isCompact_univ_iff.mp
  suffices Function.Surjective (AlgEquiv.restrictScalarsHom K :
      Gal(AlgebraicClosure K/E) →* Gal(AlgebraicClosure K/K)) by
    rw [Set.range_eq_univ.mpr this] at h
    exact h
  intro g
  have fg : g.toAlgHom.comp E.val = E.val := Subsingleton.elim _ _
  have fixed : ∀ x : E, g.toRingEquiv (algebraMap E (AlgebraicClosure K) x) =
      algebraMap E (AlgebraicClosure K) x := fun x => DFunLike.congr_fun fg x
  exact ⟨AlgEquiv.ofRingEquiv fixed, rfl⟩

variable (K : Type) [Field K] (w : ValuationSubring (AlgebraicClosure K))

theorem decomposition_closed :
    IsClosed (w.decompositionSubgroup K : Set Gal(AlgebraicClosure K/K)) := by
  apply isClosed_iff_frequently.mpr
  intro g hg
  apply MulAction.mem_stabilizer_iff.mpr
  apply ValuationSubring.ext
  intro x
  obtain ⟨h,hh,eq⟩ := (hg.and_eventually
    (((gal_eval_lc K x).comp_continuous continuous_inv).eventually_eq g)).exists
  have he : h • w = w := MulAction.mem_stabilizer_iff.mp hh
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change h⁻¹ • x = g⁻¹ • x at eq
  rw [← eq, ← ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, he]

theorem decomposition_compact : CompactSpace (w.decompositionSubgroup K) := by
  let : CompactSpace Gal(AlgebraicClosure K/K) := ag_compact K
  exact isCompact_iff_compactSpace.mp (decomposition_closed K w).isCompact

theorem inertia_closed :
    IsClosed (w.inertiaSubgroup K : Set (w.decompositionSubgroup K)) := by
  apply isClosed_iff_frequently.mpr
  intro g hg
  change MulSemiringAction.toRingAut (w.decompositionSubgroup K) (ResidueField w) g = 1
  apply DFunLike.ext
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  obtain ⟨h,hh,eq⟩ := (hg.and_eventually
    (((gal_eval_lc K x.val).comp_continuous continuous_subtype_val).eventually_eq g)).exists
  have he : h • x = g • x := Subtype.ext eq
  change g • residue w x = residue w x
  rw [← ResidueField.residue_smul, ← he, ResidueField.residue_smul]
  change MulSemiringAction.toRingAut (w.decompositionSubgroup K) (ResidueField w) h = 1 at hh
  exact DFunLike.congr_fun hh (residue w x)

theorem inertia_compact : CompactSpace (w.inertiaSubgroup K) := by
  let : CompactSpace (w.decompositionSubgroup K) := decomposition_compact K w
  exact isCompact_iff_compactSpace.mp (inertia_closed K w).isCompact

#print axioms gal_eval_lc
#print axioms ag_t2
#print axioms ag_totallyDisconnected
#print axioms ag_compact
#print axioms decomposition_closed
#print axioms decomposition_compact
#print axioms inertia_closed
#print axioms inertia_compact
end GlobalProof
end
