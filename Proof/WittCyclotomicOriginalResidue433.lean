module

public import PrimePowerCyclotomicCube433
public import WittCoefficientSection433
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section


/-! Recover the residue field, uniformizer and original Witt coefficient map
at every prime p from generation by a primitive cyclotomic coordinate. -/
noncomputable section
namespace LiftingAudit
open IsLocalRing IsDiscreteValuationRing Polynomial LiftingCharZero.PadicFixedDeterminant
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
variable {p : ℕ} [Fact p.Prime] {k O : Type*} [Field k] [Finite k] [CharP k p]
  [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra (WittVector p k) O]
local notation "W" => WittVector p k
local notation "J" x:max => Ideal.span ({x} : Set O)

theorem wittCyclotomic_originalResidue433 (π : O) (n : ℕ)
    (hζ : IsPrimitiveRoot (π + 1) (p^(n+1))) (hp : (p : O) ∈ maximalIdeal O)
    (hgen : Function.Surjective (aeval π : W[X] →ₐ[W] O)) :
    Irreducible π ∧ ∃ er : ResidueField O ≃+* k,
      ∀ w : W, er (residue O (algebraMap W O w)) = WittVector.constantCoeff w := by
  have spanEq := span_prime_of_primitive_primePower433 p (π + 1) n hζ
  rw [add_sub_cancel_right] at spanEq
  let e := (p^(n+1)).totient
  have he : 0 < e := Nat.totient_pos.mpr (pow_pos (Fact.out : p.Prime).pos _)
  have hpJ : (p : O) ∈ J π :=
    (Ideal.pow_le_self he.ne') (spanEq ▸ Ideal.mem_span_singleton_self (p : O))
  have hπmax : π ∈ maximalIdeal O := by
    apply (inferInstance : (maximalIdeal O).IsPrime).mem_of_pow_mem (n := e)
    have hle : J (p : O) ≤ maximalIdeal O := (Ideal.span_singleton_le_iff_mem _).mpr hp
    apply hle
    rw [spanEq,Ideal.span_singleton_pow]
    exact Ideal.mem_span_singleton_self _
  have hle : J π ≤ maximalIdeal O := (Ideal.span_singleton_le_iff_mem _).mpr hπmax
  let Q := O ⧸ J π
  let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top hle)
  let q := Ideal.Quotient.mk (J π)
  obtain ⟨b,hb⟩ := actual_witt_coefficient_section433 (algebraMap W O) (J π) hpJ
  have hw (w : W) : b (WittVector.constantCoeff w) = q (algebraMap W O w) :=
    (DFunLike.congr_fun hb w).symm
  have hz : q π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π)
  have hs : Function.Surjective b := by
    intro y
    obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f,hf⟩ := hgen x
    refine ⟨WittVector.constantCoeff (f.coeff 0),?_⟩
    rw [hw]
    calc
      _ = q (aeval π f) := by simp only [aeval_def,hom_eval₂,hz,eval₂_at_zero,RingHom.comp_apply]
      _ = _ := by rw [hf]; exact hx
  let eqk : Q ≃+* k := (RingEquiv.ofBijective b ⟨b.injective,hs⟩).symm
  let f : O →+* k := eqk.toRingHom.comp q
  have hk : RingHom.ker f = J π := by
    ext x
    change eqk (q x) = 0 ↔ _
    rw [← eqk.map_zero,eqk.injective.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hj : (J π).IsMaximal := hk ▸ RingHom.ker_isMaximal_of_surjective f (eqk.surjective.comp Ideal.Quotient.mk_surjective)
  have hm : J π = maximalIdeal O := hj.eq_of_le (maximalIdeal.isMaximal O).ne_top hle
  have hn : 1 < p^(n+1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt
  have hpiz : π ≠ 0 := fun h => hζ.ne_one hn (by rw [h,zero_add])
  refine ⟨irreducible_of_span_eq_maximalIdeal π hpiz hm.symm, (Ideal.quotEquivOfEq hm.symm).trans eqk,?_⟩
  intro w
  change eqk (Ideal.quotEquivOfEq hm.symm (Ideal.Quotient.mk (maximalIdeal O) (algebraMap W O w))) = _
  rw [Ideal.quotEquivOfEq_mk]
  change eqk (q (algebraMap W O w)) = _
  rw [← hw]
  exact eqk.apply_symm_apply _

#print axioms wittCyclotomic_originalResidue433
end LiftingAudit
