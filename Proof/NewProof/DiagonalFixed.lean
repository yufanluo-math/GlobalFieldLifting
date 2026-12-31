module

public import CompactFiniteRelationRows
public import PrincipalAdicDepthShift
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Length

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Stabilization of the invariant modules

For an arbitrary family of integral matrices, take one set of rows over
the base ring. Once a uniform annihilator is known, multiplication by a
complementary power of the uniformizer is an isomorphism of invariant
modules. This proves the length assertion without Smith normal form.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix LiftingAudit

variable {I R G S : Type*} [Fintype I] [DecidableEq I] [CommRing R]
  [CommRing S] [Algebra R S]

def fixedRows (A : G → Matrix I I R) : Set (I → R) :=
  {v | ∃ g : G, ∃ i : I, v = (A g - 1) i}

def Fixed (A : G → Matrix I I R) (S : Type*) [CommRing S] [Algebra R S] :
    Submodule R (I → S) where
  carrier := {v | ∀ g, (A g).map (algebraMap R S) *ᵥ v = v}
  zero_mem' := fun _ => Matrix.mulVec_zero _
  add_mem' := by
    intro v w hv hw g
    rw [Matrix.mulVec_add, hv g, hw g]
  smul_mem' := by
    intro r v hv g
    rw [Matrix.mulVec_smul, hv g]

theorem fixedRows_iff (A : G → Matrix I I R) (x : I → S) :
    x ∈ Fixed A S ↔ ∀ v ∈ fixedRows A, relationRowEvaluation x v = 0 := by
  let f := algebraMap R S
  have he (g : G) : (A g).map f *ᵥ x = x ↔ (A g - 1).map f *ᵥ x = 0 := by
    rw [Matrix.map_sub _ (map_sub f), Matrix.map_one f (map_zero f) (map_one f),
      Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  constructor
  · rintro hx _ ⟨g, i, rfl⟩
    exact congrFun ((he g).mp (hx g)) i
  · intro h g
    exact (he g).mpr (funext fun i => h _ ⟨g, i, rfl⟩)

universe u

theorem fixed_matrix [IsNoetherianRing R] (A : G → Matrix I I R) :
    ∃ T : Finset (I → R), ∀ (S : Type u) [CommRing S] [Algebra R S] (x : I → S),
      (Matrix.of (fun t : T => t.val)).map (algebraMap R S) *ᵥ x = 0 ↔ x ∈ Fixed A S := by
  obtain ⟨T, hT, hspan⟩ := exists_finset_spanning_relation_rows (R := R) (fixedRows A)
  refine ⟨T, fun S _ _ x => ?_⟩
  rw [fixedRows_iff, relationRowEvaluation_zero_iff _ T hT hspan]
  constructor
  · intro h row hr
    exact congrFun h ⟨row, hr⟩
  · exact fun h => funext fun t => h _ t.prop

variable (π : R) (A : G → Matrix I I R)
local notation "Q" => PrincipalAdicQuotient π

def up (m c : ℕ) : (I → Q c) →ₗ[R] (I → Q (m+c)) where
  toFun x i := principalAdicShift π m c (x i)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' r x := funext fun i => map_smul (principalAdicShift π m c) r (x i)

omit [DecidableEq I] in
theorem up_action (m c : ℕ) (B : Matrix I I R) (x : I → Q c) :
    up π m c (B.map (algebraMap R (Q c)) *ᵥ x) =
      B.map (algebraMap R (Q (m+c))) *ᵥ up π m c x := by
  funext i
  change principalAdicShift π m c (∑ j, algebraMap R (Q c) (B i j) * x j) =
    ∑ j, algebraMap R (Q (m+c)) (B i j) * principalAdicShift π m c (x j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Algebra.smul_def, ← Algebra.smul_def, map_smul]

def upFixed (m c : ℕ) : Fixed A (Q c) →ₗ[R] Fixed A (Q (m+c)) :=
  ((up π m c (I := I)).comp (Fixed A (Q c)).subtype).codRestrict _ (by
    intro x g
    change (A g).map (algebraMap R (Q (m+c))) *ᵥ up π m c x.val = up π m c x.val
    rw [← up_action, x.prop g])

variable [IsDomain R] (hπ : π ≠ 0)

omit [DecidableEq I] [Fintype I] in
include hπ in
theorem up_inj (m c : ℕ) : Function.Injective (up π m c (I := I)) := by
  intro x y h
  exact funext fun i => principalAdicShift_injective π hπ m c (congrFun h i)

include hπ in
omit [DecidableEq I] in
theorem fixed_stabilize (m c : ℕ)
    (hk : ∀ y ∈ Fixed A (Q (m+c)), (algebraMap R (Q (m+c)) π)^c • y = 0) :
    Function.Bijective (upFixed π A m c) := by
  refine ⟨fun _ _ h => Subtype.ext (up_inj π hπ m c (congrArg Subtype.val h)), ?_⟩
  intro y
  have hx (i : I) : ∃ x : Q c, principalAdicShift π m c x = y.val i := by
    have h := congrFun (hk y.val y.prop) i
    change (principalAdicMk π (m+c) π)^c * y.val i = 0 at h
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (y.val i)
    change principalAdicMk π (m+c) z = y.val i at hz
    rw [← hz, ← map_pow, ← map_mul] at h
    obtain ⟨b, hb⟩ := (principalAdic_mem_pow_iff π).mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    rw [Nat.add_comm m c, pow_add, mul_assoc] at hb
    have he := mul_left_cancel₀ (pow_ne_zero _ hπ) hb
    exact ⟨principalAdicMk π c b, (principalAdicShift_mk π m c b).trans
      ((congrArg (principalAdicMk π (m+c)) he.symm).trans hz)⟩
  choose x he using hx
  have heq : up π m c x = y.val := funext he
  have hm : x ∈ Fixed A (Q c) := by
    intro g
    apply up_inj π hπ m c
    rw [up_action, heq, y.prop g]
  exact ⟨⟨x, hm⟩, Subtype.ext heq⟩

include hπ in
omit [DecidableEq I] in
theorem fixed_length (c : ℕ)
    (hk : ∀ n, ∀ y ∈ Fixed A (Q n), (algebraMap R (Q n) π)^c • y = 0) (n : ℕ) (hn : c ≤ n) :
    Module.length R (Fixed A (Q n)) = Module.length R (Fixed A (Q c)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm c m]
  exact (LinearEquiv.ofBijective _ (fixed_stabilize π A hπ m c (hk _))).length_eq.symm

#print axioms fixed_length
end NewProof.Diagonal
