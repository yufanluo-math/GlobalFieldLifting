module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Tactic

@[expose] public section


namespace RegularFrobenius

section Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

open Matrix

/-- Frobenius with the prescribed diagonal ratio normalizes the standard root line. -/
theorem diagonal_mul_root (i j : ι) (t : ι → R) (Q : R) (h : t i = Q * t j) :
    diagonal t * single i j (1 : R) =
      (Q • single i j (1 : R)) * diagonal t := by
  ext a b
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases ha : i = a
  · subst a
    by_cases hb : j = b
    · subst b
      simp [Matrix.single, h]
    · simp [Matrix.single, hb]
  · simp [Matrix.single, ha]

/-- Conjugating the diagonal and the root by the same frame preserves the tame ratio. -/
theorem conjugate_diagonal_mul_root (i j : ι) (t : ι → R) (Q : R)
    (h : t i = Q * t j) (P : (Matrix ι ι R)ˣ) :
    ((P : Matrix ι ι R) * diagonal t * ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) *
      ((P : Matrix ι ι R) * single i j 1 * ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) =
    (Q • ((P : Matrix ι ι R) * single i j 1 * ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R))) *
      ((P : Matrix ι ι R) * diagonal t * ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) := by
  have hP : ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) * (P : Matrix ι ι R) = 1 := by
    simpa only [Units.val_mul, Units.val_one] using
      congrArg (fun a : (Matrix ι ι R)ˣ => (a : Matrix ι ι R)) (inv_mul_cancel P)
  have hD := diagonal_mul_root (i := i) (j := j) t Q h
  let N := single i j (1 : R)
  let D := diagonal t
  let A : Matrix ι ι R := P
  let B : Matrix ι ι R := ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)
  change (A * D * B) * (A * N * B) = (Q • (A * N * B)) * (A * D * B)
  have hcollapse (X Y : Matrix ι ι R) :
      (A * X * B) * (A * Y * B) = A * (X * Y) * B := by
    calc
      _ = A * X * (B * A) * Y * B := by noncomm_ring
      _ = _ := by rw [show B * A = 1 from hP, mul_one, mul_assoc A X Y]
  calc
    _ = A * (D * N) * B := hcollapse D N
    _ = Q • (A * (N * D) * B) := by
      rw [show D * N = (Q • N) * D from hD, smul_mul_assoc, Matrix.mul_smul, smul_mul_assoc]
    _ = Q • ((A * N * B) * (A * D * B)) := by rw [hcollapse]
    _ = _ := by rw [smul_mul_assoc]

/-- The integral frame (I+pi U) is a matrix unit whenever (pi) is in the
maximal ideal of the coefficient ring. -/
theorem one_add_uniformizer_smul_isUnit [IsLocalRing R] (π : R)
    (hπ : IsLocalRing.residue R π = 0) (U : Matrix ι ι R) :
    IsUnit (1 + π • U) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [RingHom.map_det, map_add, map_one]
  have hu : (IsLocalRing.residue R).mapMatrix (π • U) = 0 := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, hπ]
  rw [hu, add_zero, Matrix.det_one]
  exact one_ne_zero

/-- First-order root conjugation in the actual matrix ring.
The exhibited error is a matrix multiplied by (pi^2). -/
theorem root_jet_conjugation (π : R) (U N : Matrix ι ι R)
    (P : (Matrix ι ι R)ˣ) (hP : (P : Matrix ι ι R) = 1 + π • U) :
    ∃ W : Matrix ι ι R,
      (P : Matrix ι ι R) * N * ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R) - (N + π • (U * N - N * U)) = π ^ 2 • W := by
  let A : Matrix ι ι R := P
  let B : Matrix ι ι R := ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)
  let C := U * N - N * U
  have hAB : A * B = 1 := by
    simpa only [A, B, Units.val_mul, Units.val_one] using
      congrArg (fun a : (Matrix ι ι R)ˣ => (a : Matrix ι ι R)) (mul_inv_cancel P)
  have hexpand : (N + π • C) * A - A * N = π ^ 2 • (C * U) := by
    change (N + π • C) * (P : Matrix ι ι R) - (P : Matrix ι ι R) * N = _
    rw [hP]
    simp only [mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, smul_mul_assoc,
      smul_smul, pow_two]
    rw [show C = U * N - N * U from rfl, smul_sub]
    abel
  have h := congrArg (fun X => X * B) hexpand
  simp only [sub_mul, mul_assoc, hAB, mul_one, smul_mul_assoc] at h
  refine ⟨-(C * (U * B)), ?_⟩
  change A * N * B - (N + π • C) = _
  rw [mul_assoc, smul_neg, ← h]
  abel

/-- Framed Frobenius reduction transports entrywise congruence of the diagonals. -/
theorem framed_diagonal_reduction {S : Type*} [CommRing S] (f : R →+* S)
    (P : (Matrix ι ι R)ˣ) {t t' : ι → R}
    (h : ∀ i, f (t i) = f (t' i)) :
    f.mapMatrix ((P : Matrix ι ι R) * diagonal t * ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) =
      f.mapMatrix ((P : Matrix ι ι R) * diagonal t' * ((P⁻¹ : (Matrix ι ι R)ˣ) : Matrix ι ι R)) := by
  simp only [map_mul]
  congr 2
  ext i j
  by_cases he : i = j
  · subst j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, h]
  · simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_ne _ he]

end Matrix

section JointImage

variable {G M C : Type*} [Group G] [Group M] [Group C]

/-- Correct the matrix coordinate of an element in the exact joint image,
using the principal determinant-one subgroup in the common kernel. -/
theorem exact_joint_image_prescription (matrix : G →* M) (external : G →* C)
    (principal : Subgroup M)
    (hprincipal : ∀ x ∈ principal, ∃ g, external g = 1 ∧ matrix g = x)
    {y : C} {x : M} (hx : x ∈ principal)
    (hy : ∃ g, external g = y ∧ matrix g ∈ principal) :
    ∃ g, external g = y ∧ matrix g = x := by
  obtain ⟨g, hg, hmg⟩ := hy
  obtain ⟨a, ha, hma⟩ := hprincipal (x * (matrix g)⁻¹)
    (principal.mul_mem hx (principal.inv_mem hmg))
  exact ⟨a * g, by simp [ha, hg], by simp [hma, mul_assoc]⟩

/-- In a finite Galois quotient apply the framed form of Chebotarev to the
element selected in the exact joint image. -/
theorem framed_frobenius_with_coordinates (matrix : G →* M) (external : G →* C)
    (principal : Subgroup M)
    (hprincipal : ∀ x ∈ principal, ∃ g, external g = 1 ∧ matrix g = x)
    {y : C} {x : M} (hx : x ∈ principal)
    (hy : ∃ g, external g = y ∧ matrix g ∈ principal)
    {Primes : Type*} {frobenius : Primes → G → Prop}
    (chebotarev : ∀ g, ∃ v, frobenius v g) :
    ∃ v g, frobenius v g ∧ external g = y ∧ matrix g = x := by
  obtain ⟨g, hge, hgm⟩ := exact_joint_image_prescription matrix external principal hprincipal hx hy
  obtain ⟨v, hv⟩ := chebotarev g
  exact ⟨v, g, hv, hge, hgm⟩

end JointImage

#print axioms conjugate_diagonal_mul_root
#print axioms root_jet_conjugation
#print axioms framed_frobenius_with_coordinates

end RegularFrobenius
