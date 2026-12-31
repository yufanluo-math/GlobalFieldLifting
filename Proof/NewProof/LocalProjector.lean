module

public import NewProof.LocalDyadic
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The actual rational rank-one projector of §4 and its integral multiple. -/
noncomputable section
namespace NewProof.Local
open Matrix IsDiscreteValuationRing IsLocalRing
variable {R K : Type} [CommRing R] [Field K] {n : ℕ}

/-- Factorization through one column and the reverse rank inequality
obtained by extracting the leading 1 by one row and one column. -/
theorem rank_first_row {D : Matrix (Fin (n+1)) (Fin (n+1)) K}
    (h : D 0 0 = 1) (hz : ∀ i ≠ 0, ∀ j, D i j = 0) : D.rank = 1 := by
  let E : Matrix (Fin (n+1)) (Fin 1) K := Matrix.of fun i _ => if i = 0 then 1 else 0
  let V : Matrix (Fin 1) (Fin (n+1)) K := Matrix.of fun _ j => D 0 j
  have hD : D = E * V := by
    ext i j
    by_cases hi : i = 0
    · subst i; simp [Matrix.mul_apply,E,V]
    · simp [Matrix.mul_apply,E,V,hi,hz i hi]
  have h1 : E.transpose * D * E = 1 := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [Matrix.mul_apply,E,h]
  apply le_antisymm
  · have hle := (rank_mul_le_left E V).trans (rank_le_card_width E)
    rw [hD]; simpa using hle
  · have hle := (rank_mul_le_left (E.transpose * D) E).trans (rank_mul_le_right E.transpose D)
    rwa [h1,rank_one,Fintype.card_fin] at hle

def projector (φ : R →+* K) (ξ : Rˣ) (n : ℕ) : Matrix (Fin (n+2)) (Fin (n+2)) K :=
  (φ (denominator ξ n))⁻¹ • φ.mapMatrix (numerator ξ n)

/-- The projected line is the ξ-eigenline. -/
theorem eigen_first_row (φ : R →+* K) (ξ : Rˣ)
    {D : Matrix (Fin (n+2)) (Fin (n+2)) K} (hz : ∀ i ≠ 0, ∀ j, D i j = 0) :
    φ.mapMatrix (dyadicBlock ξ n) * D = φ ξ.val • D := by
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [Matrix.smul_apply,smul_eq_mul]
    change φ (dyadicBlock ξ n i 0) * D 0 j = φ ξ.val * D i j
    by_cases hi : i = 0
    · subst i; rw [block_diag]; rfl
    · rw [first_column ξ n hi,map_zero,zero_mul,hz i hi,mul_zero]
  · intro k _ hk
    rw [hz k hk,mul_zero]

theorem projector_properties (φ : R →+* K) (ξ : Rˣ) (hd : φ (denominator ξ n) ≠ 0) :
    let D := projector φ ξ n
    D * D = D ∧ D.rank = 1 ∧ Commute (φ.mapMatrix (dyadicBlock ξ n)) D ∧
      φ.mapMatrix (dyadicBlock ξ n) * D = φ ξ.val • D := by
  intro D
  have hz (i : Fin (n+2)) (hi : i ≠ 0) (j) : D i j = 0 := by
    change (φ (denominator ξ n))⁻¹ * φ (numerator ξ n i j) = 0
    rw [numerator_rows ξ hi,map_zero,mul_zero]
  have hD : D 0 0 = 1 := by
    change (φ (denominator ξ n))⁻¹ * φ (numerator ξ n 0 0) = 1
    rw [numerator_first,inv_mul_cancel₀ hd]
  refine ⟨?_,rank_first_row hD hz,((numerator_commute ξ n).map φ.mapMatrix).smul_right _,
    eigen_first_row φ ξ hz⟩
  rw [first_row_mul hz hz,hD,one_smul]

theorem cleared_projector (φ : R →+* K) (h2 : (2:K) ≠ 0) {ξ : Rˣ} {c : R}
    (hc : c * denominator ξ n = 2) :
    φ (denominator ξ n) ≠ 0 ∧
    φ.mapMatrix (c • numerator ξ n) = (2:K) • projector φ ξ n := by
  have he : φ c * φ (denominator ξ n) = 2 := by rw [← map_mul,hc,map_ofNat]
  have hd : φ (denominator ξ n) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact h2 he.symm
  refine ⟨hd,?_⟩
  rw [projector,smul_smul,← he,mul_assoc,mul_inv_cancel₀ hd,mul_one]
  exact Matrix.ext fun i j => map_mul φ c (numerator ξ n i j)

variable [IsDomain R] [IsDiscreteValuationRing R] {ξ : Rˣ} {e : ℕ}

/-- The displayed fraction over a characteristic-zero field has rank one,
and twice that exact projector is the image of an integral matrix vanishing
modulo the maximal ideal. The integral reflection has determinant -1. -/
theorem dyadic_projector (φ : R →+* K) (hK : (2:K) ≠ 0)
    (hξ : Irreducible (ξ.val-1)) (h2 : addVal R 2 = e) (he : n+2 < e) :
    let D := projector φ ξ n
    D * D = D ∧ D.rank = 1 ∧ Commute (φ.mapMatrix (dyadicBlock ξ n)) D ∧
    φ.mapMatrix (dyadicBlock ξ n) * D = φ ξ.val • D ∧
    ∃ B : Matrix (Fin (n+2)) (Fin (n+2)) R,
      φ.mapMatrix B = (2:K) • D ∧ (residue R).mapMatrix B = 0 ∧
      Commute (dyadicBlock ξ n) B ∧ (1-B)*(1-B) = 1 ∧ (1-B).det = -1 := by
  intro D
  obtain ⟨c,B,_,hc,hB,_,_,_,hcomm,hred,hs,hd⟩ := integral_projector hξ h2 he
  obtain ⟨hne,hclear⟩ := cleared_projector φ hK hc
  obtain ⟨hp,hr,hc',he'⟩ := projector_properties φ ξ hne
  exact ⟨hp,hr,hc',he',B,(congrArg φ.mapMatrix hB).trans hclear,hred,hcomm,hs,hd⟩

end NewProof.Local
