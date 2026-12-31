module

public import Unconditional.EulerPic

@[expose] public section


/-!
# A uniform nonspeciality bound

A degree-one prime gives increments of size at most one. If D has no
section nonvanishing there, then the two increments at D − nP and at
nP cannot both be one. Summation and the Riemann inequality force
deg D < 2g. This gives the usual nonspeciality bound without imposing
Riemann--Roch as an additional hypothesis.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def pointDivisor (v : Place k K) : Divisor k K := Finsupp.single v 1

@[simp] theorem deg_pointDivisor (v : Place k K) : deg (pointDivisor v) = v.deg := by
  rw [pointDivisor,deg_single,one_mul]

theorem point_pos (v : Place k K) : 0 ≤ pointDivisor v :=
  Finsupp.single_nonneg.mpr (by decide)

variable [IsFunctionField k K]

theorem zero_of_neg_deg {D : Divisor k K} (h : deg D < 0) : finrank k (L D) = 0 := by
  have ht : L D = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hn
    have hd := deg_nonneg ((mem_L_iff_le hn).mp hx)
    rw [map_add,deg_divisor,zero_add] at hd
    exact h.not_ge hd
  rw [ht,finrank_bot]

theorem exact_order {D : Divisor k K} {v : Place k K}
    (h : L D ≠ L (D - pointDivisor v)) :
    ∃ x : K, x ≠ 0 ∧ x ∈ L D ∧ v.ord x + D v = 0 := by
  classical
  by_contra! hn
  apply h
  refine le_antisymm ?_ (L_mono (sub_le_self _ (point_pos _)))
  intro x hx
  by_cases h0 : x = 0
  · rw [h0]; exact Submodule.zero_mem _
  have ha := Finsupp.le_def.mp ((mem_L_iff_le h0).mp hx)
  apply (mem_L_iff_le h0).mpr
  rw [Finsupp.le_def]
  intro w
  have hp := ha w
  have hv := hn x h0 hx
  simp only [Finsupp.add_apply,Finsupp.sub_apply,Finsupp.zero_apply,divisor_apply,
    pointDivisor,Finsupp.single_apply] at hp ⊢
  split_ifs with h
  · subst w; omega
  · omega

theorem order_not_lower {D : Divisor k K} {v : Place k K} {x : K}
    (hx : x ≠ 0) (he : v.ord x + D v = 0) : x ∉ L (D - pointDivisor v) := by
  intro h
  have hs := Finsupp.le_def.mp ((mem_L_iff_le hx).mp h) v
  simp [pointDivisor] at hs
  omega

theorem product_gap {D E : Divisor k K} {v : Place k K}
    (h : L (D+E) = L (D+E - pointDivisor v)) :
    L D = L (D - pointDivisor v) ∨ L E = L (E - pointDivisor v) := by
  by_contra! hh
  obtain ⟨x,hx,mx,ox⟩ := exact_order hh.1
  obtain ⟨y,hy,my,oy⟩ := exact_order hh.2
  have hn := mul_ne_zero hx hy
  have hm : x*y ∈ L (D+E) := by
    rw [mem_L_iff_le hn,divisor_mul hx hy,add_add_add_comm]
    exact add_nonneg ((mem_L_iff_le hx).mp mx) ((mem_L_iff_le hy).mp my)
  rw [h] at hm
  have he : v.ord (x*y) + (D+E) v = 0 := by rw [v.ord_mul hx hy,Finsupp.add_apply]; omega
  exact order_not_lower hn he hm

theorem increment_le_one {v : Place k K} (hv : v.deg = 1) (D : Divisor k K) :
    finrank k (L D) ≤ finrank k (L (D - pointDivisor v)) + 1 := by
  have h := finrank_L_le_of_le (sub_le_self D (point_pos v))
  rw [map_sub,deg_pointDivisor,hv] at h
  omega

theorem no_gap {v : Place k K} (hv : v.deg = 1) {D : Divisor k K}
    (hd : 2 * genusInt k K ≤ deg D) (hn : 0 ≤ deg D) :
    L D ≠ L (D - pointDivisor v) := by
  intro h
  let P := pointDivisor v
  have hP : deg P = 1 := by rw [show P = _ from rfl,deg_pointDivisor,hv]; rfl
  have key (n : ℕ) : finrank k (L D) + finrank k (L (n • P)) ≤
      finrank k (L (D - (n+1) • P)) + n + 1 := by
    induction n with
    | zero =>
      have hn : deg ((0 : Divisor k K) - pointDivisor v) < 0 := by
        rw [map_sub,map_zero,deg_pointDivisor,hv]; decide
      have hb := increment_le_one hv (0 : Divisor k K)
      rw [zero_of_neg_deg hn] at hb
      rw [zero_nsmul,Nat.zero_add,one_nsmul,Nat.add_zero]
      unfold P
      rw [← h]
      omega
    | succ n ih =>
      have ha := increment_le_one hv (D - (n + 1) • P)
      have hb := increment_le_one hv ((n + 1) • P)
      have hc : L (D - (n+1) • P + (n+1) • P) =
          L (D - (n+1) • P + (n+1) • P - pointDivisor v) := by
        rw [sub_add_cancel]; exact h
      have hg := product_gap hc
      have e₁ : D - (n + 1) • P - pointDivisor v = D - (n + 1 + 1) • P := by
        rw [succ_nsmul P (n+1),sub_add_eq_sub_sub]
      have e₂ : (n+1) • P - pointDivisor v = n • P := by
        rw [succ_nsmul]; exact add_sub_cancel_right _ _
      rw [e₁] at ha hg
      rw [e₂] at hb hg
      rcases hg with h₁ | h₂
      · rw [h₁] at ih
        omega
      · rw [h₂]
        omega
  let n := (deg D).toNat
  have he : (n : ℤ) = deg D := Int.toNat_of_nonneg hn
  have hl : deg (D - (n+1) • P) < 0 := by
    rw [map_sub,map_nsmul,hP,nsmul_eq_mul,mul_one]
    omega
  have h1 := key n
  rw [zero_of_neg_deg hl] at h1
  have h2 := le_genusInt D
  have h3 := le_genusInt (n • P)
  rw [map_nsmul,hP,nsmul_eq_mul,mul_one] at h3
  omega

theorem stable_rank {v : Place k K} (hv : v.deg = 1) {D : Divisor k K}
    (hd : 2 * genusInt k K ≤ deg D + 1) (hn : -1 ≤ deg D) (n : ℕ) :
    finrank k (L (D + n • pointDivisor v)) = finrank k (L D) + n := by
  induction n with
  | zero => rw [zero_nsmul,add_zero,Nat.add_zero]
  | succ n ih =>
    let P := pointDivisor v
    let E := D + (n+1) • P
    have he : deg E = deg D + (n : ℤ) + 1 := by
      unfold E P
      rw [map_add,map_nsmul,deg_pointDivisor,hv,nsmul_eq_mul]; push_cast; ring
    have ht := no_gap hv (D:=E) (by omega) (by omega)
    have hs := increment_le_one hv E
    have hg := Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne (L_mono (sub_le_self E (point_pos v))) (Ne.symm ht))
    have hx : E - pointDivisor v = D + n • pointDivisor v := by
      unfold E P
      rw [succ_nsmul,← add_assoc,add_sub_cancel_right]
    rw [hx,ih] at hs hg
    change finrank k (L E) = _
    omega

theorem nonspecial {v : Place k K} (hv : v.deg = 1) {D : Divisor k K}
    (hd : 2 * genusInt k K ≤ deg D + 1) (hn : -1 ≤ deg D) :
    deg D + 1 - (finrank k (L D) : ℤ) = genusInt k K := by
  obtain ⟨B,hB⟩ := exists_eq_genusInt (k:=k) (K:=K)
  let n := (genusInt k K - deg D + deg B).toNat
  let E := D + n • pointDivisor v
  have he : deg E = deg D + (n : ℤ) := by
    unfold E
    rw [map_add,map_nsmul,deg_pointDivisor,hv,nsmul_eq_mul]; push_cast; ring
  have hs : genusInt k K ≤ deg (E-B) := by rw [map_sub,he]; unfold n; omega
  obtain ⟨x,hx,hp⟩ := nonzero_space hs
  have hbe : B ≤ E + divisor x := by
    rw [← add_sub_assoc,sub_nonneg,add_comm] at hp
    exact hp
  have h := eq_genusInt_of_le hB hbe
  rw [map_add,deg_divisor,add_zero,finrank_L_add_divisor E hx,he,
    show finrank k (L E) = _ from stable_rank hv hd hn n] at h
  omega

#print axioms nonspecial
end GlobalProof.FF.EulerGrowth
end
