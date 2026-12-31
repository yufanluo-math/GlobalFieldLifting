module

public import RootGaussElimination
public import DiagonalRootGeneration
public import Mathlib.Tactic.Group

@[expose] public section


noncomputable section

namespace LiftingAudit.DeepSpecialLinearRootWords

open Matrix IsLocalRing RootCongruenceGroups RootGaussElimination DiagonalRootGeneration

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

local notation "SL" => SpecialLinearGroup n R

private theorem rootGroup_mono {I J : Ideal R} (h : I ≤ J) :
    (rootGroup I : Subgroup SL) ≤ rootGroup J := by
  apply Subgroup.closure_mono
  rintro _ ⟨i, j, hij, c, hc, rfl⟩
  exact ⟨i, j, hij, c, h hc, rfl⟩

private theorem deepest_le (π : R) (a : ℕ) :
    Ideal.span ({π^(a+a)} : Set R) ≤ Ideal.span {π^a} := by
  apply Ideal.span_le.mpr
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact Ideal.mem_span_singleton.mpr ⟨π^a, pow_add π a a⟩

variable [IsLocalRing R]

private theorem deepest_le_maximal (π : R) (hπ : π ∈ maximalIdeal R) (a : ℕ) (ha : 0 < a) :
    Ideal.span ({π^(a+a)} : Set R) ≤ maximalIdeal R := by
  apply Ideal.span_le.mpr
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show a+a ≠ 0 by omega)
  rw [hk, pow_succ]
  exact (maximalIdeal R).mul_mem_left _ hπ

/-- In a local coefficient ring, determinant-one matrices at doubled
    principal depth belong to the root subgroup at the original depth. -/
theorem principalCongruence_le_rootGroup (π : R) (hπ : π ∈ maximalIdeal R) (a : ℕ) (ha : 0 < a) :
    (principalCongruence (Ideal.span {π^(a+a)}) : Subgroup SL) ≤ rootGroup (Ideal.span {π^a}) := by
  intro A hA
  let I := Ideal.span ({π^(a+a)} : Set R)
  let G := rootGroup (n := n) (Ideal.span ({π^a} : Set R))
  have hIm := deepest_le_maximal π hπ a ha
  obtain ⟨L, hL, Q, hQ, hD⟩ := diagonalize I hIm A hA
  have hDdepth : L*A*Q ∈ principalCongruence I :=
    (principalCongruence I).mul_mem ((principalCongruence I).mul_mem
      (rootGroup_le_principalCongruence I hL) hA) (rootGroup_le_principalCongruence I hQ)
  have hDroot := diagonal_mem_rootGroup π a hIm (L*A*Q) hDdepth hD
  have hLm : L ∈ G := rootGroup_mono (deepest_le π a) hL
  have hQm : Q ∈ G := rootGroup_mono (deepest_le π a) hQ
  have heq : L⁻¹ * (L*A*Q) * Q⁻¹ = A := by group
  rw [← heq]
  exact G.mul_mem (G.mul_mem (G.inv_mem hLm) hDroot) (G.inv_mem hQm)

/-- Literal depth-four to depth-two factorization, also when the
    residue characteristic is two or the coefficient DVR is ramified. -/
theorem depthFour_depthTwo_word (z : R) (hz : z ∈ maximalIdeal R) (A : SL)
    (hA : A ∈ principalCongruence (Ideal.span {z^4})) :
    ∃ L : List SL, (∀ B ∈ L, B ∈ generators (Ideal.span {z^2})) ∧ L.prod = A :=
  exists_word _ (principalCongruence_le_rootGroup z hz 2 (by decide) hA)

/-- Use the actual residue characteristic for the generator of the
    depth ideals when the coefficient uniformizer may be ramified. -/
theorem depthFour_depthTwo_word_residueChar (p : ℕ) [CharP (R ⧸ maximalIdeal R) p] (A : SL)
    (hA : A ∈ principalCongruence (Ideal.span {(p : R)^4})) :
    ∃ L : List SL, (∀ B ∈ L, B ∈ generators (Ideal.span {(p : R)^2})) ∧ L.prod = A := by
  have hp : (p : R ⧸ maximalIdeal R) = 0 := (CharP.cast_eq_zero_iff (R ⧸ maximalIdeal R) p p).2 (dvd_refl p)
  have hm : (p : R) ∈ maximalIdeal R := Ideal.Quotient.eq_zero_iff_mem.mp (by
    simpa only [map_natCast] using hp)
  exact depthFour_depthTwo_word (p : R) hm A hA

#print axioms principalCongruence_le_rootGroup
#print axioms depthFour_depthTwo_word
#print axioms depthFour_depthTwo_word_residueChar

end LiftingAudit.DeepSpecialLinearRootWords
