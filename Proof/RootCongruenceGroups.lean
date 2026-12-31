module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section


noncomputable section

namespace LiftingAudit.RootCongruenceGroups

open Matrix IsLocalRing

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

def generators (I : Ideal R) : Set (SpecialLinearGroup n R) :=
  { A | ∃ (i j : n) (hij : i ≠ j) (x : R), x ∈ I ∧ A = SpecialLinearGroup.transvection hij x }

def rootGroup (I : Ideal R) : Subgroup (SpecialLinearGroup n R) := Subgroup.closure (generators I)

theorem root_mem (I : Ideal R) {i j : n} (hij : i ≠ j) {x : R} (hx : x ∈ I) :
    SpecialLinearGroup.transvection hij x ∈ rootGroup I :=
  Subgroup.subset_closure ⟨i, j, hij, x, hx, rfl⟩

/-- A product in the subgroup is a finite word in root matrices with
    coefficients in the same ideal, since inverses only negate them. -/
theorem exists_word (I : Ideal R) {A : SpecialLinearGroup n R} (hA : A ∈ rootGroup I) :
    ∃ L : List (SpecialLinearGroup n R), (∀ B ∈ L, B ∈ generators I) ∧ L.prod = A := by
  apply Subgroup.closure_induction (k := generators I) (p := fun B _ =>
    ∃ L : List (SpecialLinearGroup n R), (∀ C ∈ L, C ∈ generators I) ∧ L.prod = B)
  · intro B hB
    exact ⟨[B], fun C hC => (List.mem_singleton.mp hC).symm ▸ hB, by simp⟩
  · exact ⟨[], by simp, rfl⟩
  · intro B C _ _ hB hC
    obtain ⟨w, hw, rfl⟩ := hB
    obtain ⟨v, hv, rfl⟩ := hC
    exact ⟨w ++ v, fun D hD => (List.mem_append.mp hD).elim (hw D) (hv D), by rw [List.prod_append]⟩
  · intro B _ hB
    obtain ⟨w, hw, rfl⟩ := hB
    refine ⟨(w.map Inv.inv).reverse, ?_, (List.prod_inv_reverse w).symm⟩
    intro C hC
    rw [List.mem_reverse, List.mem_map] at hC
    obtain ⟨D, hD, rfl⟩ := hC
    obtain ⟨i, j, hij, x, hx, rfl⟩ := hw D hD
    exact ⟨i, j, hij, -x, I.neg_mem hx, SpecialLinearGroup.transvection_inv hij x⟩
  · exact hA

def principalCongruence (I : Ideal R) : Subgroup (SpecialLinearGroup n R) :=
  (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker

theorem mem_principalCongruence_iff (I : Ideal R) (A : SpecialLinearGroup n R) :
    A ∈ principalCongruence I ↔ ∀ i j, A.val i j - (1 : Matrix n n R) i j ∈ I := by
  change SpecialLinearGroup.map (Ideal.Quotient.mk I) A = 1 ↔ _
  constructor
  · intro h i j
    have hM : (Ideal.Quotient.mk I).mapMatrix A.val = (1 : Matrix n n (R ⧸ I)) := congrArg Subtype.val h
    have hM' : (Ideal.Quotient.mk I).mapMatrix A.val = (Ideal.Quotient.mk I).mapMatrix 1 :=
      hM.trans ((Ideal.Quotient.mk I).mapMatrix.map_one).symm
    have hij : (Ideal.Quotient.mk I) (A.val i j) = (Ideal.Quotient.mk I) ((1 : Matrix n n R) i j) :=
      congrArg (fun M : Matrix n n (R ⧸ I) => M i j) hM'
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, hij, sub_self]
  · intro h
    apply Subtype.ext
    change (Ideal.Quotient.mk I).mapMatrix A.val = 1
    rw [← (Ideal.Quotient.mk I).mapMatrix.map_one]
    ext i j
    change (Ideal.Quotient.mk I) (A.val i j) = (Ideal.Quotient.mk I) ((1 : Matrix n n R) i j)
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h i j)

theorem transvection_congruent (I : Ideal R) {i j : n} (hij : i ≠ j) {x : R} (hx : x ∈ I) :
    SpecialLinearGroup.transvection hij x ∈ principalCongruence I := by
  apply (mem_principalCongruence_iff I _).mpr
  intro a b
  change ((1 : Matrix n n R) + single i j x) a b - (1 : Matrix n n R) a b ∈ I
  rw [Matrix.add_apply, add_sub_cancel_left]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h
    simpa only [single_apply_same] using hx
  · rw [single_apply_of_ne i j x a b h]
    exact I.zero_mem

theorem rootGroup_le_principalCongruence (I : Ideal R) :
    (rootGroup I : Subgroup (SpecialLinearGroup n R)) ≤ principalCongruence I := by
  apply (Subgroup.closure_le (principalCongruence I)).mpr
  rintro _ ⟨i, j, hij, x, hx, rfl⟩
  exact transvection_congruent I hij hx

theorem diagUnit_of_mem_principalCongruence [IsLocalRing R] (I : Ideal R)
    (hI : I ≤ maximalIdeal R) {A : SpecialLinearGroup n R} (hA : A ∈ principalCongruence I) (i : n) :
    IsUnit (A.val i i) := by
  have hi := (mem_principalCongruence_iff I A).mp hA i i
  rw [Matrix.one_apply_eq] at hi
  apply isUnit_of_mem_nonunits_one_sub_self
  exact (mem_maximalIdeal _).mp (hI (by rw [← neg_sub]; exact I.neg_mem hi))

#print axioms exists_word
#print axioms rootGroup_le_principalCongruence
#print axioms diagUnit_of_mem_principalCongruence

end LiftingAudit.RootCongruenceGroups
