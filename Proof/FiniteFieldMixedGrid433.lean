module

public import FiniteFieldBoundedGrid433

@[expose] public section


/-! In the odd root-tangency coefficient test, the exponents
`m * r + l` separate the two tuples when their entries are at most two. -/

noncomputable section

namespace LiftingAudit

set_option Elab.async false

variable {k V : Type*} [Field k] [Fintype k] [AddCommGroup V] [Module k V]

theorem finiteFieldBoundedGrid_reindex433 {J : Type*} [Fintype J] {n d : ℕ}
    (hd : d ≤ Fintype.card k) (e : J ↪ (Fin n → Fin d)) (c : J → V)
    (h : ∀ x : Fin n → k, (∑ j, (∏ i, x i ^ (e j i).val) • c j) = 0) :
    ∀ j, c j = 0 := by
  classical
  let C : (Fin n → Fin d) → V := fun r =>
    if hr : r ∈ Set.range e then c (Classical.choose hr) else 0
  have hC (j : J) : C (e j) = c j := by
    have hr : e j ∈ Set.range e := ⟨j, rfl⟩
    simp only [C, dif_pos hr]
    exact congrArg c (e.injective (Classical.choose_spec hr))
  have hgrid (x : Fin n → k) : (∑ r, (∏ i, x i ^ (r i).val) • C r) = 0 := by
    let s := (Finset.univ : Finset J).map e
    let f : (Fin n → Fin d) → V := fun r => (∏ i, x i ^ (r i).val) • C r
    have hsub : s ⊆ Finset.univ := Finset.subset_univ _
    have hzero (r : Fin n → Fin d) (_ : r ∈ Finset.univ) (hr : r ∉ s) : f r = 0 := by
      have hnot : r ∉ Set.range e := by
        rintro ⟨j, rfl⟩
        exact hr (Finset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩)
      simp only [f, C, dif_neg hnot, smul_zero]
    change ∑ r, f r = 0
    rw [← Finset.sum_subset hsub hzero]
    simpa only [s, Finset.sum_map, f, hC] using h x
  intro j
  rw [← hC]
  exact finiteFieldBoundedGrid433 hd n C hgrid (e j)

private def finiteFieldMixedExponent433 (m : ℕ) (a : Fin 3 × Fin 3) : Fin (2 * m + 3) :=
  ⟨a.1.val * m + a.2.val, by
    have hlo := a.1.isLt
    have hle : a.1.val * m ≤ 2 * m := Nat.mul_le_mul_right m (by omega)
    have hlt := a.2.isLt
    omega⟩

private theorem finiteFieldMixedExponent_injective433 {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (finiteFieldMixedExponent433 m) := by
  intro a b hab
  have h := congrArg Fin.val hab
  change a.1.val * m + a.2.val = b.1.val * m + b.2.val at h
  have ha : a.2.val < m := lt_of_lt_of_le a.2.isLt hm
  have hb : b.2.val < m := lt_of_lt_of_le b.2.isLt hm
  have hlast : a.2.val = b.2.val := by
    have hmod := congrArg (fun x : ℕ => x % m) h
    simpa only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmod
  have hfirst : a.1.val = b.1.val := by
    rw [hlast] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h)
  exact Prod.ext (Fin.ext hfirst) (Fin.ext hlast)

theorem finiteFieldMixedGrid433 {m n : ℕ} (hm : 3 ≤ m) (hcard : 2 * m + 3 ≤ Fintype.card k)
    (c : ((Fin n → Fin 3) × (Fin n → Fin 3)) → V)
    (h : ∀ x : Fin n → k,
      (∑ r, (∏ i, x i ^ ((r.1 i).val * m + (r.2 i).val)) • c r) = 0) :
    ∀ r, c r = 0 := by
  let e : ((Fin n → Fin 3) × (Fin n → Fin 3)) ↪ (Fin n → Fin (2 * m + 3)) :=
    ⟨fun r i => finiteFieldMixedExponent433 m (r.1 i, r.2 i), fun r s hrs => by
      have hi (i : Fin n) : (r.1 i, r.2 i) = (s.1 i, s.2 i) :=
        finiteFieldMixedExponent_injective433 hm (congrFun hrs i)
      exact Prod.ext (funext fun i => congrArg Prod.fst (hi i))
        (funext fun i => congrArg Prod.snd (hi i))⟩
  exact finiteFieldBoundedGrid_reindex433 hcard e c h

#print axioms finiteFieldBoundedGrid_reindex433
#print axioms finiteFieldMixedGrid433

end LiftingAudit
