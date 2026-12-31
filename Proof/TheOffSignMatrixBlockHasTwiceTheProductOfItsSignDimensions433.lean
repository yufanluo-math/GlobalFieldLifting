module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import EveryOddResidualInvolutionHasABasisOfOriginalSignLines433

@[expose] public section


noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option quotPrecheck false

variable {E I : Type} [Field E] [Fintype I] [DecidableEq I]

/-- The anti-commutant of the original linear involution in matrix form. -/
def realAnticommutingMatrices433 (C : Matrix I I E) : Submodule E (Matrix I I E) :=
  LinearMap.ker (LinearMap.mulLeft E C + LinearMap.mulRight E C)

local notation "Off" s:arg => { p : I × I // s p.1 ≠ s p.2 }
local notation "Pos" s:arg => { i : I // s i = true }
local notation "Neg" s:arg => { i : I // s i = false }

private def offSignIndicesEquiv433 (s : I → Bool) :
    (Pos s × Neg s) ⊕ (Neg s × Pos s) ≃ Off s := by
  classical
  let f : (Pos s × Neg s) ⊕ (Neg s × Pos s) → Off s :=
    Sum.elim (fun t => ⟨(t.1.val, t.2.val), by simp [t.1.property, t.2.property]⟩)
      (fun t => ⟨(t.1.val, t.2.val), by simp [t.1.property, t.2.property]⟩)
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    rcases a with a | a <;> rcases b with b | b
    · have p := congrArg (fun t : Off s => t.val) h
      exact congrArg Sum.inl (Prod.ext (Subtype.ext (congrArg Prod.fst p)) (Subtype.ext (congrArg Prod.snd p)))
    · have p : a.1.val = b.1.val := congrArg (fun t : Off s => t.val.1) h
      have ne : (true : Bool) ≠ false := by decide
      exact (ne (a.1.property.symm.trans ((congrArg s p).trans b.1.property))).elim
    · have p : a.1.val = b.1.val := congrArg (fun t : Off s => t.val.1) h
      have ne : (false : Bool) ≠ true := by decide
      exact (ne (a.1.property.symm.trans ((congrArg s p).trans b.1.property))).elim
    · have p := congrArg (fun t : Off s => t.val) h
      exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Prod.fst p)) (Subtype.ext (congrArg Prod.snd p)))
  · rintro ⟨⟨i, j⟩, h⟩
    change s i ≠ s j at h
    cases hi : s i <;> cases hj : s j
    · exact (h (hi.trans hj.symm)).elim
    · exact ⟨Sum.inr (⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
    · exact ⟨Sum.inl (⟨i, hi⟩, ⟨j, hj⟩), rfl⟩
    · exact (h (hi.trans hj.symm)).elim

/-- Over the same characteristic-zero coefficient field, a diagonal sign
involution has only the two free off-sign blocks in its anti-commutant. -/
theorem theOffSignMatrixBlock_hasTwiceTheProductOfItsSignDimensions433
    (two : (2 : E) ≠ 0) (s : I → Bool) :
    let D := Matrix.diagonal fun i => if s i then (1 : E) else -1
    Module.finrank E (realAnticommutingMatrices433 D) =
      2 * Fintype.card (Pos s) * Fintype.card (Neg s) := by
  classical
  let d i := if s i then (1 : E) else -1
  let D := Matrix.diagonal d
  have zeroOnSame (M : Matrix I I E) :
      M ∈ realAnticommutingMatrices433 D ↔ ∀ i j, s i = s j → M i j = 0 := by
    have read (i j) : (D * M + M * D) i j = d i * M i j + M i j * d j := by
      rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    change D * M + M * D = 0 ↔ _
    constructor
    · intro h i j same
      have z : d i * M i j + M i j * d j = 0 := (read i j).symm.trans (congrArg (fun X : Matrix I I E => X i j) h)
      have hd : d j = d i := congrArg (fun b => if b then (1 : E) else -1) same.symm
      rw [hd, mul_comm (M i j), ← add_mul, ← two_mul] at z
      exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero two (by dsimp [d]; split <;> simp))
    · intro h
      apply Matrix.ext
      intro i j
      rw [read]
      by_cases hsign : s i = s j
      · rw [h i j hsign, mul_zero, zero_mul, add_zero]
        rfl
      · cases hi : s i <;> cases hj : s j <;> simp [d, hi, hj] at hsign ⊢
  let evaluate : realAnticommutingMatrices433 D →ₗ[E] (Off s → E) :=
    { toFun := fun M p => M.val p.val.1 p.val.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have bij : Function.Bijective evaluate := by
    constructor
    · intro m n equal
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      by_cases h : s i = s j
      · exact ((zeroOnSame m.val).mp m.property i j h).trans ((zeroOnSame n.val).mp n.property i j h).symm
      · exact congrFun equal ⟨(i,j), h⟩
    · intro g
      let M : Matrix I I E := Matrix.of (fun i j => if h : s i ≠ s j then g ⟨(i,j), h⟩ else 0)
      have mem : M ∈ realAnticommutingMatrices433 D := (zeroOnSame M).mpr (fun i j h => by
        change (if h' : s i ≠ s j then g ⟨(i,j), h'⟩ else 0) = 0
        exact dif_neg (not_not_intro h))
      refine ⟨⟨M, mem⟩, funext fun p => ?_⟩
      change (if h : s p.val.1 ≠ s p.val.2 then g ⟨p.val, h⟩ else 0) = g p
      rw [dif_pos p.property]
  calc
    _ = Module.finrank E (Off s → E) := (LinearEquiv.ofBijective evaluate bij).finrank_eq
    _ = Fintype.card (Off s) := Module.finrank_pi E
    _ = _ := by
      rw [← Fintype.card_congr (offSignIndicesEquiv433 s), Fintype.card_sum, Fintype.card_prod,
        Fintype.card_prod]
      rw [mul_comm (Fintype.card (Neg s)), ← two_mul, ← mul_assoc]

#print axioms theOffSignMatrixBlock_hasTwiceTheProductOfItsSignDimensions433

/-- A square-one matrix in the actual fraction field has the prescribed
anti-commutant dimension in its actual sign decomposition. -/
theorem theOriginalInvolution_antiCommutantHasItsSignDimension433
    (two : (2 : E) ≠ 0) (C : Matrix I I E) (sq : C * C = 1) :
    ∃ (b : Module.Basis I E (I → E)) (s : I → Bool),
      (∀ i, C.mulVecLin (b i) = (if s i then (1 : E) else -1) • b i) ∧
      Module.finrank E (realAnticommutingMatrices433 C) =
        2 * Fintype.card (Pos s) * Fintype.card (Neg s) := by
  classical
  have sq' (v : I → E) : C.mulVecLin (C.mulVecLin v) = v := by
    change C *ᵥ (C *ᵥ v) = v
    rw [mulVec_mulVec, sq, one_mulVec]
  obtain ⟨b, s, hs⟩ := everyOddResidualInvolutionHasABasisOfOriginalSignLines433 two C.mulVecLin sq'
  let D := Matrix.diagonal fun i => if s i then (1 : E) else -1
  let e : Matrix I I E ≃ₐ[E] Matrix I I E :=
    Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
  have eC : e C = D := by
    apply Matrix.ext
    intro i j
    change LinearMap.toMatrixAlgEquiv b (Matrix.toLinAlgEquiv' C) i j = D i j
    rw [LinearMap.toMatrixAlgEquiv_apply]
    change b.repr (C.mulVecLin (b j)) i = D i j
    rw [hs, map_smul, Finsupp.smul_apply, Module.Basis.repr_self_apply]
    by_cases h : j = i
    · subst j
      simp [D]
    · simp [D, h, Ne.symm h]
  have transported (X : Matrix I I E) :
      X ∈ realAnticommutingMatrices433 C ↔ e X ∈ realAnticommutingMatrices433 D := by
    change C * X + X * C = 0 ↔ D * e X + e X * D = 0
    rw [← eC, ← map_mul, ← map_mul, ← map_add]
    constructor
    · intro h
      rw [h, map_zero]
    · intro h
      exact e.injective (h.trans (map_zero e).symm)
  let read : realAnticommutingMatrices433 C →ₗ[E] realAnticommutingMatrices433 D :=
    ((e.toLinearMap).comp (realAnticommutingMatrices433 C).subtype).codRestrict _
      (fun X => (transported X.val).mp X.property)
  have bij : Function.Bijective read := by
    constructor
    · intro X Y equal
      exact Subtype.ext (e.injective (congrArg Subtype.val equal))
    · intro Y
      obtain ⟨X, hX⟩ := e.surjective Y.val
      have inside : X ∈ realAnticommutingMatrices433 C := (transported X).mpr (hX ▸ Y.property)
      exact ⟨⟨X, inside⟩, Subtype.ext hX⟩
  exact ⟨b, s, hs, (LinearEquiv.ofBijective read bij).finrank_eq.trans
    (theOffSignMatrixBlock_hasTwiceTheProductOfItsSignDimensions433 two s)⟩

#print axioms theOriginalInvolution_antiCommutantHasItsSignDimension433

end LiftingAudit
