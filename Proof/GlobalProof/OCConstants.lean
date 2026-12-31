module

public import NewProof.Cyclotomic
public import GlobalProof.CompactGalois
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.FieldTheory.IsSepClosed

@[expose] public section


/-!
# Arithmetic Frobenius over the rational function field

The restriction to the algebraic closure of the finite constants is
surjective by the infinite Galois correspondence. We use the separable
closure for this argument, then extend an automorphism to the algebraic
closure. In particular no perfectness of the rational function field
is needed.
-/

noncomputable section
namespace GlobalProof.OC
open IntermediateField Filter Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 125000

section
variable {F E K L : Type} [Field F] [Field E] [Field K] [Field L]
  [Algebra F E] [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
  [IsGalois F E] [IsGalois K L]

/-- Restriction to the constants, with an embedding into the separable closure. -/
private theorem lift_constant_aut (i : E →ₐ[F] L)
    (full : ∀ a : K, IsAlgebraic F a → a ∈ Set.range (algebraMap F K))
    (σ : Gal(E/F)) : ∃ g : Gal(L/K), ∀ x, g (i x) = i (σ x) := by
  let : Algebra E L := i.toRingHom.toAlgebra
  let : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let r : Gal(L/K) →* Gal(E/F) :=
    (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom F)
  have he (g : Gal(L/K)) (x : E) : i (r g x) = g (i x) :=
    AlgEquiv.restrictNormal_commutes (g.restrictScalars F) E x
  have hc : Continuous r := by
    apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
    intro U hU
    rw [map_one, krullTopology_mem_nhds_one_iff] at hU
    obtain ⟨D,fd,hD⟩ := hU
    let b := Module.finBasis F D
    have ev : ∀ᶠ g : Gal(L/K) in 𝓝 1, ∀ j, g (i (b j)) = i (b j) :=
      eventually_all.mpr fun j => (gal_eval_lc K (i (b j))).eventually_eq 1
    filter_upwards [ev] with g hg
    apply hD
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have hy' : y = ∑ j, b.repr ⟨y,hy⟩ j • (b j : E) := by
      have h := congrArg D.val (b.sum_repr ⟨y,hy⟩)
      rw [map_sum] at h
      simp only [map_smul] at h
      exact h.symm
    have hb (j) : r g (b j) = (b j : E) :=
      i.injective ((he g _).trans (hg j))
    rw [hy',map_sum]
    simp only [map_smul,hb]
  let H : ClosedSubgroup (Gal(E/F)) := ⟨r.range, (isCompact_range hc).isClosed⟩
  have hF : fixedField H.toSubgroup = (⊥ : IntermediateField F E) := by
    apply le_antisymm _ bot_le
    intro x hx
    have hfix (g : Gal(L/K)) : g (i x) = i x := by
      have h : r g x = x := (mem_fixedField_iff H.toSubgroup x).1 hx (r g) ⟨g,rfl⟩
      exact (he g x).symm.trans (congrArg i h)
    obtain ⟨a,ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (i x)).2 hfix
    have hi : IsAlgebraic F (i x) :=
      IsAlgebraic.algHom i (Algebra.IsAlgebraic.isAlgebraic (R := F) x)
    rw [← ha] at hi
    obtain ⟨b,hb⟩ := full a ((isAlgebraic_algebraMap_iff (algebraMap K L).injective).mp hi)
    refine mem_bot.mpr ⟨b, i.injective ?_⟩
    change i (algebraMap F E b) = i x
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply F K L, hb, ha]
  have topH : r.range = ⊤ := by
    change H.toSubgroup = ⊤
    rw [← InfiniteGalois.fixingSubgroup_fixedField H, hF, fixingSubgroup_bot]
  obtain ⟨g,hg⟩ := MonoidHom.range_eq_top.mp topH σ
  exact ⟨g,fun x => (he g x).symm.trans (by rw [hg])⟩

end

theorem arithmetic_frobenius (F Ω : Type) [Field F] [Fintype F] [Field Ω]
    [Algebra (RatFunc F) Ω] [Algebra.IsAlgebraic (RatFunc F) Ω] [IsAlgClosed Ω] :
    ∃ (g : Gal(Ω/RatFunc F)) (i : AlgebraicClosure F →+* Ω),
      ∀ x, g (i x) = (i x) ^ Fintype.card F := by
  let K := RatFunc F
  let : Algebra F Ω := ((algebraMap K Ω).comp (algebraMap F K)).toAlgebra
  let : IsScalarTower F K Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Normal K Ω := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  let L := separableClosure K Ω
  let : Algebra F L := IntermediateField.algebra' L
  let : IsScalarTower F K L := IntermediateField.isScalarTower L
  let : IsSepClosed L := IsSepClosure.sep_closed K
  let i : AlgebraicClosure F →ₐ[F] L := IsSepClosed.lift
  have full (a : K) (ha : IsAlgebraic F a) : a ∈ Set.range (algebraMap F K) := by
    by_contra h
    exact a.transcendental_of_ne_C (fun ⟨c,hc⟩ => h ⟨c,hc.symm⟩) ha
  obtain ⟨s,hs⟩ := lift_constant_aut i full (FiniteField.frobeniusAlgEquivOfAlgebraic F _)
  obtain ⟨g,hg⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) Ω s
  refine ⟨g,(algebraMap L Ω).comp i.toRingHom, fun x => ?_⟩
  change g (algebraMap L Ω (i x)) = (algebraMap L Ω (i x)) ^ Fintype.card F
  rw [← AlgEquiv.restrictNormal_commutes g L]
  change algebraMap L Ω ((AlgEquiv.restrictNormalHom L g) (i x)) = _
  rw [hg,hs,FiniteField.coe_frobeniusAlgEquivOfAlgebraic,map_pow,map_pow]

#print axioms arithmetic_frobenius
end GlobalProof.OC
end
