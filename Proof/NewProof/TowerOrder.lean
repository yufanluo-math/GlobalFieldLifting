module

public import NewProof.TowerFamily
public import NewProof.TowerMap
public import TheChosenDeepRootHasItsFiniteWittSpectralField433
public import TheLiteralDeeperWittOrderInclusionIsContinuous433

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Record the spectral ring and its actual comparison with the subalgebra
of the common algebraic closure. Both comparisons respect Witt coordinates. -/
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
local instance orderAdic (x : A) : WithIdeal (order[x]) := ⟨ideal[x]⟩
local notation "O[" D "]" => ultrametricIntegralRing433 (WittFiniteSpectralCarrier433 p L D)
local notation "inc[" D "]" => wittFiniteExtension_integerMap433 p L D

variable (p L s z) in
structure Layer (E : Type) [Field E] [Algebra (wittBaseField p L) E] [Module.Finite (wittBaseField p L) E]
    where
  ζ : E
  level : FieldLevel p L (s+1) E ζ
  π : O[E]
  prim : IsPrimitiveRoot (1+π) (p^(s+1))
  dvr : IsDiscreteValuationRing O[E]
  ir : Irreducible π
  max : maximalIdeal O[E] = Ideal.span {π}
  adic : IsAdic (maximalIdeal O[E])
  complete : IsAdicComplete (maximalIdeal O[E]) O[E]
  sec : L ≃+* ResidueField O[E]
  witt : (residue O[E]).comp inc[E] = sec.toRingHom.comp WittVector.constantCoeff
  equiv : O[E] ≃+* order[z]
  ct : Continuous equiv
  inv : Continuous equiv.symm
  reads : ∀ a : W, equiv (inc[E] a) = algebraMap W order[z] a
  param : equiv π = coord[z]
  root_eq : π.val = (ζ - 1 : E)

theorem layer [IsAlgClosed A] (root : IsPrimitiveRoot z (p^(s+1))) :
    ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra Q E) (_ : Module.Finite Q E),
      Nonempty (Layer p s L z E) := by
  obtain ⟨E,ef,ec,ea,em,i,ζ,eq,pr,gen,dvr,er,b,cb,literal,hb⟩ :=
    theChosenDeepRoot_hasItsFiniteWittSpectralOrder433 p L A s z root
  let : IsDiscreteValuationRing (order[z]) := dvr
  obtain ⟨_,_,_,_,_,hm,_,_⟩ :=
    theChosenWittCyclotomicLayerSuppliesTheTopologicalDataForLocalLifts433 p L A z s root
  have ad : IsAdic (maximalIdeal (order[z])) := hm.symm ▸ (rfl : IsAdic (ideal[z]))
  have hi := wittFiniteExtension_spectral_isAdic433 p L E
  have ci := ringEquiv_continuous_of_maximalIdeal_isAdic433 b.symm ad hi
  let π := b.symm coord[z]
  have hz : IsPrimitiveRoot (1 + coord[z]) (p^(s+1)) := by
    apply IsPrimitiveRoot.coe_submonoidClass_iff.mp
    change IsPrimitiveRoot (1 + (z-1)) (p^(s+1))
    rwa [add_comm,sub_add_cancel]
  have hp : IsPrimitiveRoot (1+π) (p^(s+1)) := by
    simpa only [map_add,map_one] using hz.map_of_injective b.symm.injective
  have hm' : maximalIdeal O[E] = Ideal.span {π} := by
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal b.symm,hm,Ideal.map_span,Set.image_singleton]
  have hne : π ≠ 0 := by
    intro e
    exact hp.ne_one (Nat.one_lt_pow (Nat.succ_ne_zero s) (Fact.out : p.Prime).one_lt)
      (by rw [e,add_zero])
  let : Algebra W E := wittAlgebraOfExtension p L E
  have hO : O[E] = (Algebra.adjoin W ({ζ - 1} : Set E)).toSubring := by
    rw [← gen]
    let e := wittFiniteExtension_integerEquiv433 p L E
    ext x
    exact ⟨fun h => (e.symm ⟨x,h⟩).property,fun h => (e ⟨x,h⟩).property⟩
  have hπv : (π : WittFiniteSpectralCarrier433 p L E) = (ζ-1:E) := by
    apply i.injective
    refine (literal π).symm.trans ?_
    change (b π : A) = i (ζ-1)
    rw [map_sub,eq,map_one]
    simp only [π,RingEquiv.apply_symm_apply]
    rfl
  let : IsDiscreteValuationRing O[E] := (spectral_order (ζ:=ζ) hO π hπv pr).1
  have hπ := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π hne hm'
  let : IsLocalHom b.toRingHom := IsLocalHom.of_surjective b.toRingHom b.surjective
  let e := (ResidueField.mapEquiv b).trans er
  refine ⟨E,ef,ec,ea,em,⟨⟨ζ,⟨pr,gen⟩,π,hp,inferInstance,hπ,hm',hi,
    spectralUnitBall_isAdicComplete_of_maximalIdeal_span433 π hne hm',e.symm,?_,b,cb,ci,
    fun a => (hb a).1,b.apply_symm_apply _,hπv⟩⟩⟩
  apply RingHom.ext
  intro x
  apply e.injective
  change er (residue order[z] (b (inc[E] x))) = e (e.symm (WittVector.constantCoeff x))
  rw [(hb x).1,(hb x).2,RingEquiv.apply_symm_apply]

#print axioms layer
end NewProof.Tower
end
