module

public import Unconditional.BrauerConstantSymbol
public import GlobalProof.LocalClosure

@[expose] public section


/-! When k is the full field of constants, the normalized character
is onto. The restriction argument is the one in GlobalProof.OCConstants,
now applied with the given global field. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open IntermediateField Filter Topology
set_option maxHeartbeats 1150000
set_option maxRecDepth 8500
set_option synthInstance.maxHeartbeats 118000
set_option Elab.async false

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


variable (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "S" => LocalClosure.Sep K

theorem character_onto (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
    (m : ℕ) [NeZero m] : Function.Surjective (character k K m) := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let : Fintype k := Fintype.ofFinite k
  let E := FiniteField.Extension k p m
  let : Algebra k S := IntermediateField.algebra' S
  let : IsScalarTower k K S := IntermediateField.isScalarTower S
  let : IsSepClosed S := IsSepClosure.sep_closed K
  let i : E →ₐ[k] S := IsSepClosed.lift
  obtain ⟨s,hs⟩ := lift_constant_aut i full (FiniteField.Extension.frob k p m)
  let g := (LocalClosure.restriction K).symm s
  let j : E →+* Ω := (algebraMap S Ω).comp i.toRingHom
  let : Algebra E Ω := j.toAlgebra
  have hc : Nat.card E = Nat.card k ^ m := by
    let : Fintype E := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=k),
      FiniteField.finrank_extension,Nat.card_eq_fintype_card]
  have act (x : Ω) (hx : x ^ (Nat.card k ^ m) = x) : g x = x ^ (Nat.card k ^ 1) := by
    rw [← hc] at hx
    obtain ⟨y,rfl⟩ := GroundTheory.LocalField.mem_range_of_pow_card_eq_self hx
    change g ((LocalClosure.Sep K).val (i y)) =
      ((LocalClosure.Sep K).val (i y)) ^ (Nat.card k ^ 1)
    rw [pow_one,LocalClosure.extension_apply,hs,FiniteField.Extension.frob_apply,map_pow,map_pow]
  have h : character k K m g = Multiplicative.ofAdd 1 := by
    unfold character
    simpa only [Nat.cast_one] using (constant_character k K m).choose_spec.2.2.1 g 1 act
  intro x
  refine ⟨g ^ x.toAdd.val,?_⟩
  rw [map_pow,h,← ofAdd_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  rfl

#print axioms character_onto
end GlobalProof.FF.Brauer
end
