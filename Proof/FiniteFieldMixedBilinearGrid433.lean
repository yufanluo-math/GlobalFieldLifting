module

public import FiniteFieldMixedGrid433

@[expose] public section


/-! Extract the bilinear coefficients of the odd semilinear root test
before specializing the two arrays to transvection coefficients. -/

noncomputable section

namespace LiftingAudit

set_option Elab.async false

variable {k V W : Type*} [Field k] [Fintype k] [AddCommGroup V] [AddCommGroup W]
  [Module k V] [Module k W]

theorem finiteFieldMixedBilinear_coeff_zero433 {m n : ℕ}
    (hm : 3 ≤ m) (hcard : 2 * m + 3 ≤ Fintype.card k)
    (f : V →ₗ[k] W →ₗ[k] k) (a : (Fin n → Fin 3) → V) (b : (Fin n → Fin 3) → W)
    (h : ∀ x : Fin n → k,
      f (∑ r, (∏ i, x i ^ ((r i).val * m)) • a r) (∑ l, (∏ i, x i ^ (l i).val) • b l) = 0) :
    ∀ r l, f (a r) (b l) = 0 := by
  have hgrid (x : Fin n → k) :
      (∑ u : (Fin n → Fin 3) × (Fin n → Fin 3),
        (∏ i, x i ^ ((u.1 i).val * m + (u.2 i).val)) • f (a u.1) (b u.2)) = 0 := by
    calc
      _ = f (∑ r, (∏ i, x i ^ ((r i).val * m)) • a r)
        (∑ l, (∏ i, x i ^ (l i).val) • b l) := by
          simp only [Fintype.sum_prod_type, pow_add, Finset.prod_mul_distrib,
            map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro l _
          apply Finset.sum_congr rfl
          intro r _
          ac_rfl
      _ = 0 := h x
  intro r l
  exact finiteFieldMixedGrid433 hm hcard (fun u => f (a u.1) (b u.2)) hgrid (r, l)

#print axioms finiteFieldMixedBilinear_coeff_zero433

end LiftingAudit
