module

public import NewProof.AuxTameGap

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The saturated tangent lattice in the two generator readings

The first coordinate, indexed by false, is Frobenius. The second is
inertia. Writing D for π^s lets us use integral matrices for the
conjugating directions after clearing their common denominator.
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix
variable {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] {i j : I}
    {D y : R} {x : I → Rˣ}
local notation "M" => Matrix I I R

def alpha (i j : I) : M →ₗ[R] R where
  toFun A := if Fintype.card I = 2 then A i i else A i i - A j j
  map_add' A B := by split_ifs <;> simp only [Matrix.add_apply]; abel
  map_smul' a A := by split_ifs <;> simp [mul_sub]

omit [DecidableEq I] in
theorem alpha_zero_diag {A : M} (h : ∀ a, A a a = 0) : alpha i j A = 0 := by
  change (if _ then A i i else A i i - A j j) = _
  simp [h]

omit [DecidableEq I] in
theorem trace_zero_diag {A : M} (h : ∀ a, A a a = 0) : A.trace = 0 := by
  simp [Matrix.trace,h]

def pair (A B : M) : Bool → M := fun u => cond u B A

def tangent (D : R) (x : I → Rˣ) (h : i ≠ j) (y : R) : Submodule R (Bool → M) where
  carrier := {z | (z false).trace = 0 ∧ alpha i j (z false) = 0 ∧
    ∃ (U : M) (b : R), (∀ a c, a ≠ c → cob (X x) U a c = D * z false a c) ∧
      D • z true = cob (Y h y) U + b • N i j}
  zero_mem' := by
    refine ⟨by simp,by simp,0,0,?_,?_⟩ <;> simp
  add_mem' := by
    rintro z w ⟨hz,hz',U,b,hu,hu'⟩ ⟨hw,hw',V,c,hv,hv'⟩
    refine ⟨by rw [Pi.add_apply,trace_add,hz,hw,zero_add],
      by rw [Pi.add_apply,map_add,hz',hw',zero_add],U+V,b+c,?_,?_⟩
    · intro a d had
      rw [map_add,Matrix.add_apply,hu a d had,hv a d had,Pi.add_apply,Matrix.add_apply,mul_add]
    · rw [Pi.add_apply,smul_add,hu',hv',map_add,add_smul]; abel
  smul_mem' := by
    rintro r z ⟨hz,hz',U,b,hu,hu'⟩
    refine ⟨by rw [Pi.smul_apply,trace_smul,hz,smul_zero],
      by rw [Pi.smul_apply,map_smul,hz',smul_zero],r • U,r*b,?_,?_⟩
    · intro a d had
      rw [map_smul,Matrix.smul_apply,hu a d had,Pi.smul_apply,Matrix.smul_apply,
        smul_eq_mul,smul_eq_mul,mul_left_comm]
    · rw [Pi.smul_apply,smul_comm D r,hu',smul_add,smul_smul,map_smul]

theorem tangent_cob (D : R) (x : I → Rˣ) (h : i ≠ j) (y : R) (U : M) :
    pair (cob (X x) U) (cob (Y h y) U) ∈ tangent D x h y := by
  refine ⟨trace_zero_diag (cob_X_diag x U),alpha_zero_diag (cob_X_diag x U),D • U,0,?_,?_⟩
  · intro a b _
    rw [map_smul,Matrix.smul_apply]
    rfl
  · rw [map_smul,zero_smul,add_zero]
    rfl

omit [Fintype I] in
theorem root_iff (i j : I) (A : M) :
    (∃ b : R, A = b • N i j) ↔ ∀ a b, ¬(i = a ∧ j = b) → A a b = 0 := by
  constructor
  · rintro ⟨b,rfl⟩ a c hac
    rw [Matrix.smul_apply,N,single_apply_of_ne _ _ _ _ _ hac,smul_zero]
  · intro h
    refine ⟨A i j,?_⟩
    ext a b
    by_cases hab : i = a ∧ j = b
    · obtain ⟨rfl,rfl⟩ := hab
      simp [N]
    · rw [Matrix.smul_apply,N,single_apply_of_ne _ _ _ _ _ hab,smul_zero,h a b hab]

#print axioms tangent_cob
end NewProof.AuxTame
