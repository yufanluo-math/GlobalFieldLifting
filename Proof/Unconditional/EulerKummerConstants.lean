module

public import Unconditional.EulerPicBound

@[expose] public section


/-!
# Counting Kummer classes with constant representatives
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false

theorem bounded_fibres {A B : Type} [Finite B] (f : A → B) {n : ℕ}
    (h : ∀ b : B, Finite {a // f a = b} ∧ Nat.card {a // f a = b} ≤ n) :
    Finite A ∧ Nat.card A ≤ Nat.card B * n := by
  haveI : ∀ b : B, Finite {a // f a = b} := fun b => (h b).1
  haveI : Finite A := Finite.of_equiv _ (Equiv.sigmaFiberEquiv f)
  exact ⟨inferInstance,fibre_count f (fun b => (h b).2)⟩

theorem bounded_mono {A : Type} {m n : ℕ} (h : Finite A ∧ Nat.card A ≤ m)
    (hm : m ≤ n) : Finite A ∧ Nat.card A ≤ n := ⟨h.1,h.2.trans hm⟩

theorem bounded_empty {A : Type} [IsEmpty A] (n : ℕ) : Finite A ∧ Nat.card A ≤ n :=
  ⟨inferInstance,by simp⟩

variable {k K I : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
  {p : ℕ}

def separated (p : ℕ) (x : I → Kˣ) : Prop :=
  ∀ i j (u : Kˣ), u ^ p = x i / x j → i = j

theorem unit_divisor_pow (x : Kˣ) (n : ℕ) :
    divisor (x^n : Kˣ).val = n • (divisor x.val : Divisor k K) := by
  ext v
  rw [divisor_apply,Finsupp.smul_apply,divisor_apply,Units.val_pow_eq_pow_val,
    Place.ord_pow,nsmul_eq_mul]

theorem div_ratio (x y : Kˣ) :
    divisor (x/y : Kˣ).val = (divisor x.val : Divisor k K) - divisor y.val := by
  rw [Units.val_div_eq_div_val,divisor_div x.ne_zero y.ne_zero]

theorem div_product (x y : Kˣ) :
    divisor (x*y : Kˣ).val = (divisor x.val : Divisor k K) + divisor y.val := by
  exact divisor_mul x.ne_zero y.ne_zero

variable [Finite k]

theorem constant_classes [NeZero p] (x : I → Kˣ) (hs : separated p x)
    (hc : ∀ i, (divisor (x i).val : Divisor k K) = 0) :
    Finite I ∧ Nat.card I ≤ p := by
  let U := {a : Kˣ // (divisor a.val : Divisor k K) = 0}
  haveI : Nonempty U := ⟨1,by rw [Units.val_one,divisor_one]⟩
  haveI : Finite (L (0 : Divisor k K)) := Module.finite_of_finite k
  let g (u : U) : L (0 : Divisor k K) := ⟨u.val.val,
    (mem_L_iff_le u.val.ne_zero).mpr (by rw [u.property,add_zero])⟩
  haveI : Finite U := Finite.of_injective g
    (fun _ _ h => Subtype.ext (Units.ext (congrArg Subtype.val h)))
  haveI : Finite I := Finite.of_injective (fun i => (⟨x i,hc i⟩ : U))
    (fun i j h => hs i j 1 (by rw [one_pow,show x i = x j from congrArg Subtype.val h,div_self']))
  let f (z : I × U) : U := ⟨x z.1 * z.2.val^p,by
    rw [div_product,unit_divisor_pow,hc,z.2.property,smul_zero,add_zero]⟩
  have hf (c : U) : Nat.card {z // f z = c} ≤ p := by
    let R := {z // f z = c}
    rcases isEmpty_or_nonempty R with h | hw
    · exact (bounded_empty (A:=R) p).2
    let w := Classical.choice hw
    have he (z : R) : x z.val.1 * z.val.2.val ^ p = x w.val.1 * w.val.2.val ^ p :=
      congrArg Subtype.val (z.property.trans w.property.symm)
    have hi (z : R) : z.val.1 = w.val.1 := by
      apply hs _ _ (w.val.2.val / z.val.2.val)
      rw [_root_.div_pow,div_eq_div_iff_mul_eq_mul,mul_comm]
      exact (he z).symm
    have hu (z : R) : z.val.2.val ^ p = w.val.2.val ^ p := by
      have h := he z
      rw [hi z] at h
      exact mul_left_cancel h
    let a (z : R) : rootsOfUnity p K := ⟨z.val.2.val / w.val.2.val,by
      change (z.val.2.val / w.val.2.val)^p = 1
      rw [_root_.div_pow,hu z,div_self']⟩
    apply le_trans _ (card_rootsOfUnity K p)
    apply Nat.card_le_card_of_injective a
    intro z t hzt
    exact Subtype.ext (Prod.ext ((hi z).trans (hi t).symm)
      (Subtype.ext (div_left_inj.mp (congrArg Subtype.val hzt))))
  have h := fibre_count f hf
  rw [Nat.card_prod,mul_comm (Nat.card U)] at h
  exact ⟨inferInstance,Nat.le_of_mul_le_mul_right h Nat.card_pos⟩

#print axioms constant_classes
end GlobalProof.FF.EulerGrowth
end
