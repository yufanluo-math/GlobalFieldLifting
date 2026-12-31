module

public import PadicResidueGeneratorLiftsOnTheOriginalCoefficientOrder433
public import FiniteWittResidueExtension
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Nakayama

@[expose] public section


noncomputable section

open scoped Padic IntermediateField
open Polynomial IsLocalRing

namespace LiftingAudit.NumberField

universe u

variable (p : ℕ) [Fact p.Prime]
variable (R : Type u) [CommRing R] [IsLocalRing R] [Algebra ℤ_[p] R]
  [Finite (ResidueField R)] [CharP (ResidueField R) p]

local notation "k" => ResidueField R
local notation "W" => WittVector p k
local notation "W₀" => WittVector p (ZMod p)
local notation "red" => (WittVector.constantCoeff : W →+* k)
local notation "j₀" => (ZMod.castHom (dvd_refl p) k)
local instance : Algebra (ZMod p) k := padicPrimeResidueAlgebra433 p R
local instance : Algebra ℤ_[p] W :=
  ((WittVector.map j₀).comp (WittVector.equiv p).symm.toRingHom).toAlgebra

omit [Algebra ℤ_[p] R] in
private theorem finiteWittOverPadicIntegers433 : Module.Finite ℤ_[p] W := by
  let : Algebra W₀ W := (WittVector.map j₀).toAlgebra
  let : Module.Finite W₀ W := finiteWittResidueExtension p j₀
  apply Module.Finite.of_equiv_equiv (WittVector.equiv p) (RingEquiv.refl W)
  apply RingHom.ext
  intro a
  change WittVector.map j₀ ((WittVector.equiv p).symm (WittVector.equiv p a)) = WittVector.map j₀ a
  rw [RingEquiv.symm_apply_apply]

omit [Algebra ℤ_[p] R] [Finite k] in
private theorem reduceWittAtThePadicIntegers433 :
    (red).comp (algebraMap ℤ_[p] W) = (j₀).comp PadicInt.toZMod := by
  have hz : ∀ t : ℤ_[p], t ∈ maximalIdeal ℤ_[p] → red (algebraMap ℤ_[p] W t) = 0 := by
    intro t ht
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at ht
    obtain ⟨b, rfl⟩ := ht
    rw [map_mul, map_natCast, map_mul, map_natCast, CharP.cast_eq_zero k p, zero_mul]
  ext t
  have h := hz _ (PadicInt.toZMod_spec t)
  rw [ZMod.cast_eq_val, map_sub, map_sub, sub_eq_zero, map_natCast, map_natCast] at h
  change red (algebraMap ℤ_[p] W t) = j₀ (PadicInt.toZMod t)
  exact h.trans (by rw [← map_natCast j₀, ZMod.natCast_zmod_val])

omit [Algebra ℤ_[p] R] in
private theorem liftPrimitiveRootToWitt433
    (a₀ : k) (f : ℤ_[p][X]) (hm : f.Monic)
    (hread : f.map PadicInt.toZMod = minpoly (ZMod p) a₀) :
    ∃ w : W, f.eval₂ (algebraMap ℤ_[p] W) w = 0 ∧ red w = a₀ := by
  let J : Ideal W := Ideal.span {(p : W)}
  let : IsAdicComplete J W := WittVector.isAdicCompleteIdealSpanP
  let q := f.map (algebraMap ℤ_[p] W)
  let w₀ : W := WittVector.teichmuller p a₀
  have hw₀ : red w₀ = a₀ := WittVector.teichmuller_coeff_zero p a₀
  have eval_read (s : ℤ_[p][X]) :
      red ((s.map (algebraMap ℤ_[p] W)).eval w₀) = (s.map PadicInt.toZMod).eval₂ j₀ a₀ := by
    rw [← eval₂_at_apply, eval₂_map, eval₂_map, reduceWittAtThePadicIntegers433 p R, hw₀]
  have h₁ : q.eval w₀ ∈ J := by
    change ((f.map (algebraMap ℤ_[p] W)).eval w₀) ∈ Ideal.span {(p : W)}
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, eval_read, hread]
    exact minpoly.aeval (ZMod p) a₀
  have h₂ : IsUnit (Ideal.Quotient.mk J (q.derivative.eval w₀)) := by
    let e : (W ⧸ J) ≃+* k := WittVector.quotientPEquiv
    let x := Ideal.Quotient.mk J (q.derivative.eval w₀)
    have h : IsUnit (e x) := by
      apply isUnit_iff_ne_zero.mpr
      change red (((f.map (algebraMap ℤ_[p] W)).derivative).eval w₀) ≠ 0
      rw [derivative_map, eval_read, ← derivative_map f (PadicInt.toZMod : ℤ_[p] →+* ZMod p), hread]
      exact (Algebra.IsSeparable.isSeparable (ZMod p) a₀).aeval_derivative_ne_zero
        (minpoly.aeval (ZMod p) a₀)
    have hback := h.map e.symm.toRingHom
    change IsUnit (e.symm (e x)) at hback
    rwa [e.symm_apply_apply] at hback
  obtain ⟨w, hw, hdiff⟩ := HenselianRing.is_henselian q (hm.map _) w₀ h₁ h₂
  refine ⟨w, ?_, ?_⟩
  · simpa only [q, IsRoot, eval_map] using hw
  · change w - w₀ ∈ Ideal.span {(p : W)} at hdiff
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero, hw₀] at hdiff
    exact hdiff

/-- The Witt vectors of the very same residue field embed into the original
complete coefficient order, with its actual reduction equal to constant coefficient. -/
theorem originalCoefficientOrderContainsWittOfItsOwnResidue433
    [IsAdicComplete (maximalIdeal R) R] (hbase : Function.Injective (algebraMap ℤ_[p] R)) :
    ∃ j : W →ₐ[ℤ_[p]] R, Function.Injective j ∧ (residue R).comp j.toRingHom = red := by
  obtain ⟨a₀, f, hgen, hm, hread, hirr⟩ := padicPolynomialOfAnOriginalFiniteResidueGenerator433 p R
  have hroot := minpoly.aeval (ZMod p) a₀
  have hderiv := (Algebra.IsSeparable.isSeparable (ZMod p) a₀).aeval_derivative_ne_zero hroot
  obtain ⟨a, ha, ha₀⟩ := liftPadicPolynomialRootWithItsOriginalResidue433 p R f hm a₀
    (by rw [hread]; exact hroot) (by rw [hread]; exact hderiv)
  obtain ⟨w, hw, hw₀⟩ := liftPrimitiveRootToWitt433 p R a₀ f hm hread
  let A := AdjoinRoot f
  let wMap : A →ₐ[ℤ_[p]] W := AdjoinRoot.liftAlgHom f (Algebra.ofId _ _) w hw
  let aMap : A →ₐ[ℤ_[p]] R := AdjoinRoot.liftAlgHom f (Algebra.ofId _ _) a ha
  have hsame (x : A) : residue R (aMap x) = red (wMap x) := by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
    simp only [aMap, wMap]
    change residue R (q.eval₂ (algebraMap ℤ_[p] R) a) = red (q.eval₂ (algebraMap ℤ_[p] W) w)
    rw [hom_eval₂, hom_eval₂, ha₀, hw₀, padicReductionThroughOriginalCoefficientOrder433 p R,
      reduceWittAtThePadicIntegers433 p R]
    rfl
  have hgen' : Algebra.adjoin (ZMod p) ({a₀} : Set k) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsAlgebraic.of_finite _ _),
      hgen, IntermediateField.top_toSubalgebra]
  have hwgen (b : W) : ∃ x : A, red (wMap x) = red b := by
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top] at hgen'
    obtain ⟨q, hq⟩ := hgen' (red b)
    obtain ⟨g, rfl⟩ := Polynomial.map_surjective _ (ZMod.ringHom_surjective PadicInt.toZMod) q
    refine ⟨AdjoinRoot.mk f g, ?_⟩
    simp only [wMap]
    change red (g.eval₂ (algebraMap ℤ_[p] W) w) = red b
    rw [hom_eval₂, hw₀, reduceWittAtThePadicIntegers433 p R,
      ← eval₂_map]
    exact hq
  have hsurj : Function.Surjective wMap := by
    let : Module.Finite ℤ_[p] W := finiteWittOverPadicIntegers433 p R
    exact (LinearMap.range_eq_top (f := wMap.toLinearMap)).mp (by
    apply eq_top_iff.mpr
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (maximalIdeal_le_jacobson (⊥ : Ideal ℤ_[p]))
    intro b _
    obtain ⟨x, hx⟩ := hwgen b
    refine Submodule.mem_sup.mpr ⟨wMap x, ⟨x, rfl⟩, b - wMap x, ?_, by abel⟩
    rw [Ideal.smul_top_eq_map, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span,
      Set.image_singleton, map_natCast, Submodule.restrictScalars_mem,
      ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hx.symm)
  let : Module.Finite ℤ_[p] A := hm.finite_adjoinRoot
  let : IsDomain A := AdjoinRoot.isDomain_of_prime
    ((hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).mpr hirr).prime
  have injectiveOfInjectiveBase {S : Type u} [CommRing S] [Algebra ℤ_[p] S]
      (g : A →ₐ[ℤ_[p]] S) (hinj : Function.Injective (algebraMap ℤ_[p] S)) :
      Function.Injective g := by
    refine (RingHom.injective_iff_ker_eq_bot g.toRingHom).mpr ?_
    apply Ideal.eq_bot_of_comap_eq_bot (R := ℤ_[p])
    change Ideal.comap (algebraMap ℤ_[p] A) (RingHom.ker g.toRingHom) = ⊥
    rw [RingHom.comap_ker, show g.toRingHom.comp (algebraMap ℤ_[p] A) = algebraMap ℤ_[p] S from
      RingHom.ext g.commutes, (RingHom.injective_iff_ker_eq_bot (algebraMap ℤ_[p] S)).mp hinj]
  have hwInj := injectiveOfInjectiveBase wMap (by
    change Function.Injective ((WittVector.map j₀).comp (WittVector.equiv p).symm.toRingHom)
    exact (WittVector.map_injective (p := p) j₀ (j₀).injective).comp (WittVector.equiv p).symm.injective)
  have haInj := injectiveOfInjectiveBase aMap hbase
  let e : A ≃ₐ[ℤ_[p]] W := AlgEquiv.ofBijective wMap ⟨hwInj, hsurj⟩
  refine ⟨aMap.comp e.symm.toAlgHom, haInj.comp e.symm.injective, ?_⟩
  apply RingHom.ext
  intro b
  exact (hsame (e.symm b)).trans (congrArg red (e.apply_symm_apply b))

#print axioms originalCoefficientOrderContainsWittOfItsOwnResidue433

end LiftingAudit.NumberField
