module

public import GlobalProof.QuadKummer
public import GlobalProof.QuadDescent

@[expose] public section


/-!
# Comparison of the local and global square roots

If the square of the quotient of two roots reduces to one, its reduction
is 1 or −1. Every decomposition automorphism fixes both possibilities.
Since the residue characteristic is odd, such an automorphism cannot
negate that quotient.
-/
noncomputable section
namespace GlobalProof.FF.Quad
open IsLocalRing
variable {K : Type} [Field K]
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Ω" => AlgebraicClosure K

open scoped Classical in
def rootSign (z : Ω) (hf : ∀ g : Γ, g (z^2) = z^2) : Γ →* ℤˣ where
  toFun g := if g z = z then 1 else -1
  map_one' := if_pos rfl
  map_mul' g h := by
    change (if g (h z) = z then (1 : ℤˣ) else -1) = _
    by_cases hh : h z = z
    · simp only [hh,if_true,mul_one]
    have hn : h z = -z := (sq_eq_sq_iff_eq_or_eq_neg.mp
      ((map_pow h z 2).symm.trans (hf h))).resolve_left hh
    rw [if_neg hh,hn,map_neg]
    have hne : -z ≠ z := fun e => hh (hn.trans e)
    by_cases hg : g z = z
    · rw [if_pos hg,hg,if_neg hne,one_mul]
    have hm : g z = -z := (sq_eq_sq_iff_eq_or_eq_neg.mp
      ((map_pow g z 2).symm.trans (hf g))).resolve_left hg
    rw [if_neg hg,hm,neg_neg,if_pos rfl,neg_mul_neg,one_mul]

theorem rootSign_lc (z : Ω) (hf : ∀ g : Γ, g (z^2) = z^2) :
    IsLocallyConstant (rootSign z hf) := by
  classical
  exact (gal_eval_lc K z).comp (fun t => if t = z then (1 : ℤˣ) else -1)

private theorem quotient_fixed (w : ValuationSubring Ω) (h₂ : (2 : ResidueField w) ≠ 0)
    (u : Ω) (hu : Reduces w (u^2) 1) (g : w.decompositionSubgroup K)
    (hf : g.val (u^2) = u^2) : g.val u = u ∧ u ≠ 0 := by
  obtain ⟨a,ha,he⟩ := hu
  have hm : u ∈ w := by
    apply (w.valuation_le_one_iff _).mp
    apply (pow_le_one_iff_of_nonneg (zero_le : 0 ≤ w.valuation u) (by decide : 2 ≠ 0)).mp
    rw [← map_pow,← ha]
    exact (w.valuation_le_one_iff _).mpr a.property
  let b : w := ⟨u,hm⟩
  have hb : b^2 = a := Subtype.ext ha.symm
  have hr : (residue w b)^2 = 1 := by rw [← map_pow,hb,he]
  have hn : residue w b ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at hr
    exact zero_ne_one hr
  have hnr : u ≠ 0 := by
    intro e
    have h : b = 0 := Subtype.ext e
    exact hn (by rw [h,map_zero])
  refine ⟨?_,hnr⟩
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp ((map_pow g.val u 2).symm.trans hf)).resolve_right ?_
  intro hg
  have hneg : g • b = -b := Subtype.ext hg
  have heq : residue w (g • b) = residue w b := by
    rw [ResidueField.residue_smul]
    rcases sq_eq_one_iff.mp hr with h|h <;> simp [h]
  rw [hneg,map_neg] at heq
  exact (mul_ne_zero h₂ hn) (by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact heq)

theorem rootSign_local (c : Cross K 2) (v : FinPrime K) (s : D (base v) →* ℤˣ)
    (x : Ω) (hx : x ≠ 0) (he : ∀ g : D (base v), g.val x = (((s g).val : ℤ) : Ω) * x)
    (z : Ω) (hf : ∀ g : Γ, g (z^2) = z^2)
    {d : ℕ} (hd : Odd d) (hr : Reduces (base v).w (z^2 / (x^2)^d) 1) :
    (rootSign z hf).comp (D (base v)).subtype = s := by
  classical
  apply MonoidHom.ext
  intro g
  have h₂ : (2 : ResidueField (base v).w) ≠ 0 := by
    simpa using residue_nz Nat.prime_two (away c v) (base v).liesOver
  let u := z / x^d
  have hu : u^2 = z^2 / (x^2)^d := by
    unfold u
    rw [div_pow,← pow_mul,← pow_mul,mul_comm d 2]
  have hfu : g.val (u^2) = u^2 := by
    rw [hu,map_div₀,hf,map_pow,square_fixed v s he]
  obtain ⟨hgu,hnu⟩ := quotient_fixed (base v).w h₂ u (hu.symm ▸ hr) g hfu
  have hez : z = u * x^d := (div_mul_cancel₀ _ (pow_ne_zero d hx)).symm
  have hg : g.val z = u * (g.val x)^d := by
    nth_rw 1 [hez]
    rw [map_mul,hgu,map_pow]
  change (if g.val z = z then (1 : ℤˣ) else -1) = s g
  rcases Int.units_eq_one_or (s g) with hs|hs
  · apply Eq.trans _ hs.symm
    apply if_pos
    rw [hg,he,hs]
    simpa using hez.symm
  · apply Eq.trans _ hs.symm
    apply if_neg
    have hz : z ≠ 0 := hez.symm ▸ mul_ne_zero hnu (pow_ne_zero d hx)
    have h₂' : (2 : Ω) ≠ 0 := by
      have hk : (2:K) ≠ 0 := fun h => c.ne
        (CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using h))
      simpa only [map_ofNat] using (map_ne_zero (algebraMap K Ω)).mpr hk
    have hgz : g.val z = -z := by
      rw [hg,he,hs]
      simp only [Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,hd.neg_pow,mul_neg]
      exact congrArg Neg.neg hez.symm
    rw [hgz]
    intro e
    exact (mul_ne_zero h₂' hz) (by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact e)

#print axioms rootSign
#print axioms rootSign_lc
#print axioms rootSign_local
end GlobalProof.FF.Quad
end
