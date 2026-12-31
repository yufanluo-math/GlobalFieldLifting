module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Polynomial.Eval.Irreducible

@[expose] public section


noncomputable section

open scoped Padic IntermediateField
open Polynomial IsLocalRing

namespace LiftingAudit.NumberField

variable (p : ℕ) [Fact p.Prime]
variable (R : Type*) [CommRing R] [IsLocalRing R] [Algebra ℤ_[p] R]
  [CharP (ResidueField R) p]

@[instance_reducible]
def padicPrimeResidueAlgebra433 : Algebra (ZMod p) (ResidueField R) :=
  (ZMod.castHom (dvd_refl p) _).toAlgebra

local instance : Algebra (ZMod p) (ResidueField R) := padicPrimeResidueAlgebra433 p R

/-- The reduction on the original coefficient order restricts to the actual
p-adic reduction map on its integral prime coefficients. -/
theorem padicReductionThroughOriginalCoefficientOrder433 :
    (residue R).comp (algebraMap ℤ_[p] R) =
      (algebraMap (ZMod p) (ResidueField R)).comp PadicInt.toZMod := by
  have hz : ∀ t : ℤ_[p], t ∈ maximalIdeal ℤ_[p] →
      residue R (algebraMap ℤ_[p] R t) = 0 := by
    intro t ht
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at ht
    obtain ⟨b, rfl⟩ := ht
    simp
  ext t
  have h := hz _ (PadicInt.toZMod_spec t)
  have hv : (ZMod.cast (PadicInt.toZMod t) : ℤ_[p]) = ((PadicInt.toZMod t).val : ℤ_[p]) :=
    ZMod.cast_eq_val _
  rw [hv, map_sub, map_sub, sub_eq_zero, map_natCast, map_natCast] at h
  change residue R (algebraMap ℤ_[p] R t) =
    algebraMap (ZMod p) (ResidueField R) (PadicInt.toZMod t)
  exact h.trans (by rw [← map_natCast (algebraMap (ZMod p) (ResidueField R)), ZMod.natCast_zmod_val])

/-- A simple root of the reduced polynomial has an exact lift to the same
complete coefficient order. Its residue is the prescribed root. -/
theorem liftPadicPolynomialRootWithItsOriginalResidue433
    [IsAdicComplete (maximalIdeal R) R] (f : ℤ_[p][X]) (hf : f.Monic)
    (a₀ : ResidueField R)
    (ha : (f.map PadicInt.toZMod).eval₂ (algebraMap (ZMod p) (ResidueField R)) a₀ = 0)
    (hd : (f.map PadicInt.toZMod).derivative.eval₂
      (algebraMap (ZMod p) (ResidueField R)) a₀ ≠ 0) :
    ∃ a : R, f.eval₂ (algebraMap ℤ_[p] R) a = 0 ∧ residue R a = a₀ := by
  let g := f.map (algebraMap ℤ_[p] R)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a₀
  have eval_read (q : ℤ_[p][X]) :
      residue R ((q.map (algebraMap ℤ_[p] R)).eval b) =
        (q.map PadicInt.toZMod).eval₂ (algebraMap (ZMod p) (ResidueField R)) (residue R b) := by
    rw [← eval₂_at_apply, eval₂_map, eval₂_map, padicReductionThroughOriginalCoefficientOrder433 p R]
  have h₁ : g.eval b ∈ maximalIdeal R :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((eval_read f).trans ha)
  have h₂ : IsUnit (Ideal.Quotient.mk (maximalIdeal R) (g.derivative.eval b)) := by
    change IsUnit (residue R (g.derivative.eval b))
    apply isUnit_iff_ne_zero.mpr
    change residue R (g.derivative.eval b) ≠ 0
    rw [show g.derivative = f.derivative.map (algebraMap ℤ_[p] R) from
      derivative_map f (algebraMap ℤ_[p] R), eval_read]
    rw [← derivative_map f (PadicInt.toZMod : ℤ_[p] →+* ZMod p)]
    exact hd
  obtain ⟨a, ha, hab⟩ := HenselianRing.is_henselian g (hf.map _) b h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · simpa only [g, IsRoot, eval_map] using ha
  · have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hab
    change residue R (a - b) = 0 at hz
    rwa [map_sub, sub_eq_zero] at hz

omit [Algebra ℤ_[p] R] in
/-- An exact finite residue generator has a monic p-adic polynomial lift that
is irreducible over the original p-adic fraction field. -/
theorem padicPolynomialOfAnOriginalFiniteResidueGenerator433 [Finite (ResidueField R)] :
    ∃ (a₀ : ResidueField R) (f : ℤ_[p][X]),
      (ZMod p)⟮a₀⟯ = ⊤ ∧ f.Monic ∧
      f.map PadicInt.toZMod = minpoly (ZMod p) a₀ ∧
      Irreducible (f.map (algebraMap ℤ_[p] ℚ_[p])) := by
  obtain ⟨a₀, ha₀⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) (ResidueField R)
  have hi : IsIntegral (ZMod p) a₀ := IsIntegral.of_finite _ _
  have hl : minpoly (ZMod p) a₀ ∈ lifts (PadicInt.toZMod : ℤ_[p] →+* ZMod p) :=
    (lifts_iff_coeff_lifts _).mpr fun _ => ZMod.ringHom_surjective _ _
  obtain ⟨f, hf, _, hm⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic hi)
  refine ⟨a₀, f, ha₀, hm, hf, ?_⟩
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[p])).mp
  exact Polynomial.Monic.irreducible_of_irreducible_map PadicInt.toZMod f hm
    (by rw [hf]; exact minpoly.irreducible hi)

#print axioms padicReductionThroughOriginalCoefficientOrder433
#print axioms liftPadicPolynomialRootWithItsOriginalResidue433
#print axioms padicPolynomialOfAnOriginalFiniteResidueGenerator433

end LiftingAudit.NumberField
