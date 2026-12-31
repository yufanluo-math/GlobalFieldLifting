module

public import Unconditional.BrauerInflateBoth
public import Mathlib

@[expose] public section


/-! Norms split the carry factor set on a finite cyclic quotient. -/
noncomputable section
namespace GlobalProof.FF.Tsen
open NewProof.Temporary.PT NewProof.Moving.Number
set_option Elab.async false
set_option maxRecDepth 6400
set_option maxHeartbeats 700000

variable {G A : Type} [Group G] [CommGroup A] [MulDistribMulAction G A] {m : ℕ} [NeZero m]

def partialNorm (t : G) (y : A) (i : ℕ) := ∏ j ∈ Finset.range i, (t^j) • y

theorem partial_add (t : G) (y : A) (i j : ℕ) :
    partialNorm t y (i+j) = partialNorm t y i * t^i • partialNorm t y j := by
  induction j with
  | zero => simp [partialNorm]
  | succ j ih =>
    have h (a : ℕ) : partialNorm t y (a+1) = partialNorm t y a * (t^a) • y :=
      Finset.prod_range_succ _ _
    rw [← Nat.add_assoc,h,ih,h,smul_mul',pow_add,mul_smul,mul_assoc]

theorem carry_formula (ν : G →* Multiplicative (ZMod m))
    (t : G) (ht : ν t = Multiplicative.ofAdd 1)
    (y : A) (hy : ∀ u, ν u = 1 → u • y = y) :
    ∀ g h : G,
      partialNorm t y m ^ carry (ν g).toAdd (ν h).toAdd = factor (fun a => partialNorm t y (ν a).toAdd.val) g h := by
  let P := partialNorm t y
  have ht' (i : ℕ) : (ν (t^i)).toAdd = (i : ZMod m) := by
    rw [map_pow ν,ht,← ofAdd_nsmul,nsmul_eq_mul,mul_one]
    rfl
  have he {g h : G} (e : ν g = ν h) (i : ℕ) : g • P i = h • P i := by
    have q : (h⁻¹*g) • P i = P i := by
      unfold P partialNorm
      rw [Finset.smul_prod']
      refine Finset.prod_congr rfl (fun a _ => ?_)
      rw [← mul_smul, ← inv_smul_eq_iff]
      rw [← mul_smul]
      exact hy _ (by simp [e,mul_assoc])
    simpa only [← mul_smul,mul_inv_cancel_left] using congrArg (fun x => h • x) q
  have shift (r i : ℕ) : P (m*r+i) = P m ^ r * P i := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,add_comm (m*r),add_assoc]
      change partialNorm _ _ _ = _
      rw [partial_add,he (g:=t^m) (h:=1)
        (Multiplicative.toAdd.injective (by rw [ht',ZMod.natCast_self,map_one]; rfl)),one_smul]
      change P m * P (m*r+i) = _
      rw [ih,pow_succ',mul_assoc]
  intro g h
  let x := (ν g).toAdd
  let z := (ν h).toAdd
  have eq : ν g = ν (t ^ x.val) :=
    Multiplicative.toAdd.injective (by rw [ht',ZMod.natCast_zmod_val])
  have s : m * carry x z + (x+z).val = x.val+z.val := by
    rw [carry,ZMod.val_add,Nat.div_add_mod]
  rw [factor,map_mul,toAdd_mul,he eq]
  change P m ^ carry x z = P x.val * t^x.val • P z.val / P (x+z).val
  have eq' := shift (carry x z) (x+z).val
  rw [s] at eq'
  have eq'' : P x.val * t ^ x.val • P z.val = P (x.val+z.val) := (partial_add t y _ _).symm
  rw [eq'',eq',mul_div_cancel_right]

theorem carry_split (ν : G →* Multiplicative (ZMod m))
    (t : G) (ht : ν t = Multiplicative.ofAdd 1)
    (y : A) (hy : ∀ u, ν u = 1 → u • y = y) :
    ∃ b : G → A, ∀ g h : G,
      partialNorm t y m ^ carry (ν g).toAdd (ν h).toAdd = factor b g h := by
  exact ⟨_,carry_formula ν t ht y hy⟩

theorem carry_split_lc [TopologicalSpace G] (ν : G →* Multiplicative (ZMod m))
    (lc : IsLocallyConstant ν) (t : G) (ht : ν t = Multiplicative.ofAdd 1)
    (y : A) (hy : ∀ u, ν u = 1 → u • y = y) :
    ∃ b : G → A, IsLocallyConstant b ∧ ∀ g h : G,
      partialNorm t y m ^ carry (ν g).toAdd (ν h).toAdd = factor b g h := by
  exact ⟨_,lc.comp (fun i => partialNorm t y i.toAdd.val),carry_formula ν t ht y hy⟩

#print axioms carry_split_lc
#print axioms carry_split
end GlobalProof.FF.Tsen
end
