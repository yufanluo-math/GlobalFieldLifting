module

public import FunctionFieldConstantFrobenius
public import GroundTheory.ProfiniteCohomology.Procyclic
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section


noncomputable section

namespace LiftingAudit.FunctionFieldConstantProcyclic

open CategoryTheory Polynomial FiniteField GroundTheory.ProfCoh
open FunctionFieldRestrictedLocalization FunctionFieldConstantFrobenius

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1100000
set_option quotPrecheck false

variable (k : Type) [Field k] [Fintype k]

theorem frobenius_pow_apply (n : ℕ) (x : SeparableClosure k) :
    (arithmeticFrobenius k ^ n) x = x ^ (Fintype.card k ^ n) := by
  simp only [arithmeticFrobenius, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, pow_iterate]

/-- The field fixed by the nth power of arithmetic Frobenius in the actual
separable closure of the finite base field. -/
def fixedByPower (n : ℕ) : IntermediateField k (SeparableClosure k) :=
  IntermediateField.fixedField (Subgroup.zpowers (arithmeticFrobenius k ^ n))

theorem mem_fixedByPower_iff (n : ℕ) (x : SeparableClosure k) :
    x ∈ fixedByPower k n ↔ x ^ (Fintype.card k ^ n) = x := by
  rw [fixedByPower, IntermediateField.mem_fixedField_iff, ← frobenius_pow_apply k]
  constructor
  · intro hx
    exact hx _ (Subgroup.mem_zpowers _)
  · intro hx f hf
    obtain ⟨j, rfl⟩ := hf
    let H : Subgroup (Absolute k) :=
      { carrier := {g | g x = x}
        one_mem' := rfl
        mul_mem' := by
          intro a b ha hb
          change a (b x) = x
          change a x = x at ha
          change b x = x at hb
          rw [hb, ha]
        inv_mem' := by
          intro a ha
          change a.symm x = x
          change a x = x at ha
          rw [← ha, AlgEquiv.symm_apply_apply]
          exact ha.symm }
    exact H.zpow_mem hx j

theorem card_fixedByPower (n : ℕ) (hn : n ≠ 0) :
    Nat.card (fixedByPower k n) = Fintype.card k ^ n := by
  let P : k[X] := X ^ (Fintype.card k ^ n) - X
  have hdeg : P.natDegree = Fintype.card k ^ n :=
    FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ hn Fintype.one_lt_card
  have hneq : P ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact (pow_ne_zero _ Fintype.card_ne_zero) hdeg.symm
  have hsep : P.Separable := by
    obtain ⟨p, hp⟩ := CharP.exists k
    let : CharP k p := hp
    obtain ⟨e, _, hcard⟩ := FiniteField.card k p
    exact galois_poly_separable p _ (hcard.symm ▸ dvd_trans
      (dvd_pow_self p e.ne_zero) (dvd_pow_self (p ^ (e : ℕ)) hn))
  have hroot (x : SeparableClosure k) : x ∈ P.rootSet (SeparableClosure k) ↔ x ∈ fixedByPower k n := by
    rw [mem_fixedByPower_iff]
    rw [mem_rootSet_of_ne hneq]
    simp [P, sub_eq_zero]
  have rootCard := card_rootSet_eq_natDegree hsep (IsSepClosed.splits_codomain (f := algebraMap k (SeparableClosure k)) P hsep)
  rw [hdeg] at rootCard
  have eqSets : P.rootSet (SeparableClosure k) = (fixedByPower k n : Set (SeparableClosure k)) := by
    ext x
    exact hroot x
  exact (Nat.card_congr (Equiv.setCongr eqSets)).symm.trans (by simpa [Nat.card_eq_fintype_card] using rootCard)


theorem finite_fixedByPower (n : ℕ) (hn : n ≠ 0) :
    Finite (fixedByPower k n) :=
  (Nat.card_pos_iff.mp ((card_fixedByPower k n hn).symm ▸ pow_pos Fintype.card_pos _)).2

theorem finrank_fixedByPower (n : ℕ) (hn : n ≠ 0) :
    Module.finrank k (fixedByPower k n) = n := by
  let : Finite (fixedByPower k n) := finite_fixedByPower k n hn
  let : Fintype (fixedByPower k n) := Fintype.ofFinite _
  apply Nat.pow_right_injective (Fintype.one_lt_card (α := k))
  change Fintype.card k ^ Module.finrank k (fixedByPower k n) = Fintype.card k ^ n
  rw [← Module.card_eq_pow_finrank, ← Nat.card_eq_fintype_card, card_fixedByPower k n hn]


/-- The arithmetic generator projects to the generator of every cyclic
quotient of the prescribed positive order, with open kernel. -/
theorem isZHatGenerator : IsZHatGenerator (arithmeticFrobenius k) := by
  refine ⟨topologicalGenerator k, ?_⟩
  intro n hn
  let L := fixedByPower k n
  let : Finite L := finite_fixedByPower k n hn.ne'
  let : Module.Finite k L := inferInstanceAs (Module.Finite k L)
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  have hrank : Module.finrank k L = n := finrank_fixedByPower k n hn.ne'
  have hfinpow := FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k L
  have hgen (g : L ≃ₐ[k] L) : g ∈ Subgroup.zpowers φ := by
    obtain ⟨j, rfl⟩ := hfinpow.surjective g
    exact (Subgroup.zpowers φ).pow_mem (Subgroup.mem_zpowers φ) j.val
  have hcard : Nat.card (L ≃ₐ[k] L) = n :=
    (Nat.card_congr (Equiv.ofBijective _ hfinpow)).symm.trans (by rw [Nat.card_fin, hrank])
  let e := zmodMulEquivOfGenerator hgen hcard
  let ρ : Absolute k →* (L ≃ₐ[k] L) := AlgEquiv.restrictNormalHom L
  let q := e.symm.toMonoidHom.comp ρ
  have hρ : ρ (arithmeticFrobenius k) = φ := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    change ((AlgEquiv.restrictNormalHom L (arithmeticFrobenius k)) x : SeparableClosure k) = (φ x).val
    rw [AlgEquiv.restrictNormalHom_apply]
    change x.val ^ Fintype.card k = (x ^ Fintype.card k).val
    rfl
  refine ⟨q, ?_, ?_⟩
  · have hk : q.ker = L.fixingSubgroup := by
      ext g
      rw [← L.restrictNormalHom_ker, MonoidHom.mem_ker, MonoidHom.mem_ker]
      exact e.symm.map_eq_one_iff
    rw [hk]
    exact L.fixingSubgroup_isOpen
  · change e.symm (ρ (arithmeticFrobenius k)) = Multiplicative.ofAdd 1
    rw [hρ]
    exact zmodMulEquivOfGenerator_symm_apply_generator hgen hcard

#print axioms isZHatGenerator

end LiftingAudit.FunctionFieldConstantProcyclic
