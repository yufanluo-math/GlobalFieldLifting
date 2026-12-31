module

-- The section count below adapts the monomial argument in
-- leanprover-community/riemann-hypothesis (40e56bab),
-- GroundTheory/FunctionField/ExistsBoundDegSubFinrankL.lean.
public import Unconditional.EulerPic

@[expose] public section


/-!
# Estimating the genus by the poles of an arbitrary rational basis
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000
set_option Elab.async false

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]

theorem genus_basis {x : K} (hx : Transcendental k x)
    (b₀ : Basis (Fin (finrank (IntermediateField.adjoin k {x}) K))
      (IntermediateField.adjoin k {x}) K) :
    genusInt k K ≤ ∑ j, deg (poleDivisor (b₀ j) : Divisor k K) := by
  classical
  have := finiteDimensional_adjoin hx
  let F := IntermediateField.adjoin k {x}
  let n := finrank F K
  let b := b₀
  set B : Divisor k K := poleDivisor x with hBdef
  set C : Divisor k K := ∑ j, poleDivisor (b j) with hCdef
  have hB : 0 ≤ B := poleDivisor_nonneg x
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => poleDivisor_nonneg _
  have hCj : ∀ j, (poleDivisor (b j) : Divisor k K) ≤ C := fun j =>
    Finset.single_le_sum (f := fun j => (poleDivisor (b j) : Divisor k K))
      (fun j _ => poleDivisor_nonneg _) (Finset.mem_univ j)
  have key : ∀ l : ℕ, ((l + 1 : ℤ) * n) ≤ finrank k (L (l • B + C)) := by
    intro l
    set D : Divisor k K := l • B + C with hD'
    have hmem : ∀ p : Fin (l + 1) × Fin n, x ^ (p.1 : ℕ) * b p.2 ∈ L D := by
      rintro ⟨i, j⟩ v
      rw [map_mul, map_pow]
      have hx' := valuation_le_exp_poleDivisor x v
      have hb' := (valuation_le_exp_poleDivisor (b j) v).trans
        (WithZero.exp_le_exp.2 (Finsupp.le_def.1 (hCj j) v))
      have hBv : 0 ≤ B v := by simpa using Finsupp.le_def.1 hB v
      have hil : ((i : ℕ) : ℤ) ≤ l := by exact_mod_cast Nat.lt_succ_iff.1 i.2
      calc v.valuation x ^ (i : ℕ) * v.valuation (b j)
          ≤ WithZero.exp (B v) ^ (i : ℕ) * WithZero.exp (C v) :=
            mul_le_mul' (pow_le_pow_left' hx' _) hb'
        _ ≤ WithZero.exp (D v) := by
            rw [← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_le_exp]
            simp only [hD', Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
            have := mul_le_mul_of_nonneg_right hil hBv
            linarith
    let G : Fin (l + 1) × Fin n → L D := fun p => ⟨x ^ (p.1 : ℕ) * b p.2, hmem p⟩
    have hli : LinearIndependent k G := by
      apply LinearIndependent.of_comp (L D).subtype
      have hb' : LinearIndependent k fun i : Fin (l + 1) =>
          (IntermediateField.AdjoinSimple.gen k x) ^ (i : ℕ) := by
        apply LinearIndependent.of_comp F.val.toLinearMap
        have h := linearIndependent_pow_of_transcendental hx (l + 1)
        have heq : (F.val.toLinearMap ∘ fun i : Fin (l + 1) =>
            (IntermediateField.AdjoinSimple.gen k x) ^ (i : ℕ)) =
            fun i : Fin (l + 1) => x ^ (i : ℕ) := by
          funext i
          simp
        rw [heq]
        exact h
      convert linearIndependent_smul hb' b.linearIndependent using 1
      funext p
      simp [G, Algebra.smul_def]
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    have : ((l + 1 : ℕ) * n : ℕ) ≤ (finrank k (L D) : ℤ) := by exact_mod_cast hcard
    push_cast at this
    linarith
  have hdegB : deg B = n := deg_poleDivisor hx
  have hn1 : 0 < n := Module.finrank_pos
  obtain ⟨D,hD⟩ := exists_eq_genusInt (k:=k) (K:=K)
  let l := (genusInt k K + deg D - deg C).toNat
  let E := l • B + C
  have hE : deg E = (l : ℤ) * n + deg C := by
    unfold E
    rw [map_add,map_nsmul,hdegB,nsmul_eq_mul]
  have hl : genusInt k K ≤ deg (E-D) := by
    have ht := Nat.le_mul_of_pos_right l hn1
    have hle : (l : ℤ) ≤ l * (n : ℤ) := by exact_mod_cast ht
    rw [map_sub,hE]
    have hh : genusInt k K + deg D - deg C ≤ (l : ℤ) := Int.self_le_toNat _
    omega
  obtain ⟨z,hz,h⟩ := nonzero_space hl
  have hd : D ≤ E + divisor z := by
    rw [← add_sub_assoc,sub_nonneg,add_comm] at h
    exact h
  have he := eq_genusInt_of_le hD hd
  rw [map_add,deg_divisor,add_zero,finrank_L_add_divisor E hz,hE] at he
  have hkey : ((l + 1 : ℤ) * n) ≤ finrank k (L E) := key l
  have hh : genusInt k K ≤ deg C := by linarith
  rw [hCdef,map_sum] at hh
  exact hh

#print axioms genus_basis
end GlobalProof.FF.EulerGrowth
end
