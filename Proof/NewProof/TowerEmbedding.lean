module

public import NewProof.TowerOrder

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The low coefficient field embeds in the chosen higher one. This
construction keeps track of the two maps from W(L), so it also fixes
the residue-field embedding, rather than choosing an arbitrary isomorphism. -/
noncomputable section
namespace NewProof.Tower
open IsLocalRing LiftingCharZero.PadicFixedDeterminant LiftingAudit NewProof.Framed
open scoped Padic
set_option maxRecDepth 4400
set_option maxHeartbeats 3000000

variable {p s d h : ℕ} [Fact p.Prime] {L A : Type} [Field L] [Finite L] [CharP L p]
    [Field A] [Algebra (wittBaseField p L) A] {z z₀ : A}
local notation "W" => WittVector p L
local notation "Q" => wittBaseField p L
local instance : Algebra W A := wittAlgebraOfExtension p L A
local notation "order[" x "]" => shiftedCyclotomicCoefficientAlgebra433 W A x
local notation "coord[" x "]" => shiftedCyclotomicCoordinate433 W A x
local notation "ideal[" x "]" => Ideal.span ({coord[x]} : Set order[x])
attribute [local instance] orderAdic
local notation "O[" D "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L D)
local notation "inc[" D "]" => wittFiniteExtension_integerMap433 p L D

variable {E D : Type} [Field E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]
    [Field D] [Algebra (wittBaseField p L) D] [Module.Finite (wittBaseField p L) D]

namespace Layer
open NewProof.Graded NewProof.Bootstrap

theorem extension (U : Layer p s L z₀ D) (V : Layer p (s+d) L z E)
    (eq : z^(p^d) = z₀) (B : Parameters O[E] V.π p (s+d+1) h) (hd : h ≤ p^d) :
    letI := V.dvr
    ∃ M : DeepMap B O[D], M.ext = U.sec.symm.trans V.sec ∧
      ∀ a : W, M.g (inc[D] a) = inc[E] a := by
  let : IsDiscreteValuationRing O[E] := V.dvr
  obtain ⟨f,lit,par⟩ := shiftedCyclotomicCoefficientInclusion433 W A z₀ z (p^d) eq
  have cf := theLiteralDeeperWittOrderInclusion_isContinuous433 W A z₀ z (p^d) eq f lit
  have inj : Function.Injective f := fun x y h =>
    Subtype.ext ((lit x).symm.trans ((congrArg (fun u : order[z] => (u:A)) h).trans (lit y)))
  let g := V.equiv.symm.toRingHom.comp (f.toRingHom.comp U.equiv.toRingHom)
  have incg (a : W) : g (inc[D] a) = inc[E] a := by
    change V.equiv.symm (f (U.equiv _)) = _
    rw [U.reads,f.commutes,← V.reads,RingEquiv.symm_apply_apply]
  have pg : g U.π = (1+V.π)^(p^d)-1 := by
    change V.equiv.symm (f (U.equiv _)) = _
    rw [U.param,par,← V.param,map_sub,map_pow,map_add,map_one,RingEquiv.symm_apply_apply,add_comm]
  have kills := deep_parameter B g hd pg U.max
  let e := U.sec.symm.trans V.sec
  have res (x : O[D]) : residue O[E] (g x) = e (residue O[D] x) := by
    obtain ⟨a,ha⟩ := WittVector.constantCoeff_surjective p (U.sec.symm (residue O[D] x))
    have hx : x-inc[D] a ∈ maximalIdeal O[D] := by
      rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
      exact (congrArg U.sec ha).trans (U.sec.apply_symm_apply _) |>.symm.trans
        (DFunLike.congr_fun U.witt a).symm
    have hh : g (x-inc[D] a) ∈ maximalIdeal O[E] :=
      Ideal.pow_le_self (Nat.ne_of_gt B.pos) (Ideal.Quotient.eq_zero_iff_mem.mp (kills hx))
    rw [← residue_eq_zero_iff,map_sub,incg,map_sub,sub_eq_zero] at hh
    exact hh.trans ((DFunLike.congr_fun V.witt a).trans (congrArg V.sec ha))
  exact ⟨⟨g,V.equiv.symm.injective.comp (inj.comp U.equiv.injective),
    V.inv.comp (cf.comp U.ct),e,res,kills⟩,rfl,incg⟩

#print axioms extension
end Layer
end NewProof.Tower
end
