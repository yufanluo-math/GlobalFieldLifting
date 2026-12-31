module

public import PrincipalAdicMatrixKernel
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section


/-! Entrywise lifting of the centralizer of an elementary matrix over a
surjective ring map, and the literal reduction of an integral increment. -/
noncomputable section
namespace LiftingAudit.MarkedRoot
open Matrix
set_option Elab.async false
variable {O R I : Type*} [CommRing O] [CommRing R] [Fintype I] [DecidableEq I]

abbrev root (R : Type*) [CommRing R] (i j : I) := Matrix.single i j (1 : R)

theorem centralizer_iff (C : Matrix I I R) (i j : I) :
    Commute C (root R i j) ↔
      (∀ a : I, a ≠ i → C a i = 0) ∧ (∀ b : I, b ≠ j → C j b = 0) ∧ C i i = C j j := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      have e := congrArg (fun M : Matrix I I R => M a j) h.eq
      simpa only [root, Matrix.mul_single_apply_same, mul_one,
        Matrix.single_mul_apply_of_ne 1 i j a j ha C] using e
    · intro b hb
      have e := congrArg (fun M : Matrix I I R => M i b) h.symm.eq
      simpa only [root, Matrix.single_mul_apply_same, one_mul,
        Matrix.mul_single_apply_of_ne 1 i j i b hb C] using e
    · have e := congrArg (fun M : Matrix I I R => M i j) h.eq
      simpa only [root, Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, mul_one, one_mul] using e
  · rintro ⟨hc, hr, hd⟩
    ext a b
    by_cases ha : a = i
    · subst a
      by_cases hb : b = j
      · subst b
        simpa only [root, Matrix.mul_single_apply_same, Matrix.single_mul_apply_same, mul_one, one_mul] using hd
      · simp only [root, Matrix.mul_single_apply_of_ne 1 i j i b hb C,
          Matrix.single_mul_apply_same, one_mul, hr b hb]
    · by_cases hb : b = j
      · subst b
        simp only [root, Matrix.mul_single_apply_same, mul_one, hc a ha,
          Matrix.single_mul_apply_of_ne 1 i j a j ha C]
      · simp only [root, Matrix.mul_single_apply_of_ne 1 i j a b hb C,
          Matrix.single_mul_apply_of_ne 1 i j a b ha C]

theorem lift_commuting (r : O →+* R) (hr : Function.Surjective r)
    (i j : I) (hij : i≠j) (C : Matrix I I R) (h : Commute C (root R i j)) :
    ∃ L : Matrix I I O, r.mapMatrix L=C ∧ Commute L (root O i j) := by
  classical
  choose s hs using hr
  let L : Matrix I I O := Matrix.of fun a b =>
    if (a≠i ∧ b=i) ∨ (a=j ∧ b≠j) then 0
    else if a=j ∧ b=j then s (C i i) else s (C a b)
  obtain ⟨hc,hr',hd⟩ := (centralizer_iff C i j).mp h
  refine ⟨L,?_,(centralizer_iff L i j).mpr ⟨?_,?_,?_⟩⟩
  · ext a b
    change r (if (a≠i ∧ b=i) ∨ (a=j ∧ b≠j) then 0 else if a=j ∧ b=j then s (C i i) else s (C a b))=_
    split
    · rename_i h
      rcases h with ⟨ha,rfl⟩ | ⟨rfl,hb⟩
      · rw [map_zero,hc a ha]
      · rw [map_zero,hr' b hb]
    · split
      · rename_i h
        obtain ⟨rfl,rfl⟩ := h
        simpa only [hs] using hd
      · apply hs
  · intro a ha
    simp [L,ha]
  · intro b hb
    simp [L,hb]
  · simp [L,hij,hij.symm]

theorem increment_reduction (π : O) (d l : ℕ) (hl : l≤d) (L : Matrix I I O) :
    (principalAdicMk π (d+l)).mapMatrix (1+π^d • L) =
      (principalMatrixExp π d l hl (Multiplicative.ofAdd ((principalAdicMk π l).mapMatrix L))).val := by
  change _=1+principalMatrixShift π d l _
  rw [map_add,map_one]
  congr 1

theorem map_root (r : O →+* R) (i j : I) : r.mapMatrix (root O i j)=root R i j := by
  ext a b
  change r (if i=a ∧ j=b then 1 else 0) = if i=a ∧ j=b then 1 else 0
  split <;> simp

#print axioms centralizer_iff
#print axioms lift_commuting
#print axioms increment_reduction
#print axioms map_root
end LiftingAudit.MarkedRoot
