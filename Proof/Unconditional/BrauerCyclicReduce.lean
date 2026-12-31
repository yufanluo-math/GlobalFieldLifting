module

public import NewProof.TemporaryCyclicClosed
public import Mathlib.Tactic.Abel

@[expose] public section


/-! A factor set inflated from a cyclic quotient is cohomologous to
the carry factor set. The product over one period is fixed by the
whole group, even if the action on coefficients is nontrivial. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Moving.Number
set_option maxRecDepth 7500
set_option maxHeartbeats 900000
variable {G A : Type} [Group G] [CommGroup A] [MulDistribMulAction G A]
    {m : ℕ} [NeZero m]

theorem cyclic_reduce (ν : G →* Multiplicative (ZMod m)) (onto : Function.Surjective ν)
    (w : G → G → A)
    (coc : ∀ g h k, w g h * w (g*h) k = g • w h k * w g (h*k))
    (normalized : ∀ n, ν n = 1 → ∀ g, w n g = 1 ∧ w g n = 1) :
    ∃ (x : A) (b : ZMod m → A), (∀ g : G, g • x = x) ∧
      ∀ g h, w g h = x ^ carry (ν g).toAdd (ν h).toAdd *
        (g • b (ν h).toAdd / b (ν (g*h)).toAdd * b (ν g).toAdd) := by
  obtain ⟨t,ht⟩ := onto (Multiplicative.ofAdd 1)
  have ht' (i : ℕ) : (ν (t^i)).toAdd = (i : ZMod m) := by
    rw [map_pow ν,ht,← ofAdd_nsmul,nsmul_eq_mul,mul_one]
    rfl
  have eq₁ (g h k : G) (he : ν h = ν k) : w g h = w g k := by
    let n := h⁻¹*k
    have hn : ν n = 1 := by unfold n; rw [map_mul,map_inv,he,inv_mul_cancel]
    have a := coc g h n
    rw [(normalized n hn _).2,(normalized n hn _).2,smul_one,mul_one,one_mul] at a
    rw [show h*n = k from mul_inv_cancel_left h k] at a
    exact a
  have eq₂ (g h k : G) (he : ν g = ν h) : w g k = w h k := by
    let n := g⁻¹*h
    have hn : ν n = 1 := by unfold n; rw [map_mul,map_inv,he,inv_mul_cancel]
    have a := coc g n k
    rw [(normalized n hn _).2,(normalized n hn _).1,smul_one,one_mul,one_mul,
      show g*n = h from mul_inv_cancel_left g h] at a
    exact (eq₁ g k (n*k) (by rw [map_mul,hn,one_mul])).trans a.symm
  let P (j : ℕ) := ∏ i ∈ Finset.range j, w (t^i) t
  have step (j : ℕ) : P (j+1) = P j * w (t^j) t := Finset.prod_range_succ _ _
  have htm : ν (t^m) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [ht',ZMod.natCast_self]
    rfl
  have per (n : ℕ) : P (m+n) = P m * P n := by
    induction n with
    | zero => simp [P]
    | succ i ih =>
      have h : w (t^(m+i)) t = w (t^i) t := eq₂ _ _ _ (by rw [pow_add,map_mul,htm,one_mul])
      rw [← Nat.add_assoc,step,ih,h,step,mul_assoc]
  have prod (q n : ℕ) : P (n + m * q) = P m ^ q * P n := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_comm _ m,per,ih,pow_succ',mul_assoc]
  have formula (g : G) (i : ℕ) (hi : ν (t^i) = ν g) (j : ℕ) :
      w g (t^j) = P (i+j) / (P i * (g • P j)) := by
    induction j with
    | zero =>
      rw [pow_zero,(normalized 1 (map_one ν) g).2]
      simp [P]
    | succ j ih =>
      have h := coc g (t^j) t
      have h' : w (g*t^j) t = w (t^(i+j)) t := eq₂ _ _ _ (by rw [pow_add,map_mul,map_mul,hi])
      rw [ih,h',← pow_succ] at h
      rw [← Nat.add_assoc,step,step,smul_mul']
      rw [← mul_left_cancel_iff (a:=g • w (t^j) t),← h]
      apply Additive.ofMul.injective
      simp only [ofMul_mul,ofMul_div]
      abel
  have fix (g : G) : g • P m = P m := by
    let i := (ν g).toAdd.val
    have hi : ν (t^i) = ν g :=
      Multiplicative.toAdd.injective ((ht' _).trans (ZMod.natCast_zmod_val _))
    have h := formula g i hi m
    rw [(normalized _ htm _).2,Nat.add_comm,per,mul_comm (P m)] at h
    exact (mul_left_cancel (div_eq_one.mp h.symm)).symm
  refine ⟨P m,fun i => (P i.val)⁻¹,fix,?_⟩
  intro g h
  let i := (ν g).toAdd
  let j := (ν h).toAdd
  have hi : ν (t^i.val) = ν g :=
    Multiplicative.toAdd.injective ((ht' _).trans (ZMod.natCast_zmod_val _))
  have hj : ν (t^j.val) = ν h :=
    Multiplicative.toAdd.injective ((ht' _).trans (ZMod.natCast_zmod_val _))
  have he : P (i.val+j.val) = P m ^ carry i j * P (i+j).val := by
    have hP := prod (carry i j) (i+j).val
    rw [ZMod.val_add,carry,Nat.mod_add_div] at hP
    simpa only [ZMod.val_add,carry] using hP
  rw [eq₁ _ _ _ hj.symm,formula g i.val hi,he,map_mul ν,smul_inv']
  change P m ^ carry i j * P (i+j).val / (P i.val * (g • P j.val)) =
    P m ^ carry i j * ((g • P j.val)⁻¹ / (P (i+j).val)⁻¹ * (P i.val)⁻¹)
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div,ofMul_inv]
  abel

#print axioms cyclic_reduce
end GlobalProof.FF.Brauer
end
