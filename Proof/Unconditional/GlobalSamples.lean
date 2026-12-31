module

public import Unconditional.GlobalKummer
public import Unconditional.GlobalUnits

@[expose] public section


/-!
# Independent Kummer classes of units

For a nonempty finite set T of primes, adjoining one prime contributes
p independent choices of an exponent. At a singleton one has the p
choices coming from the constant units. No hypothesis that the
constant field is algebraically closed in the function field is used.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open GroundTheory.FunctionField
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ζ : K} (hz : IsPrimitiveRoot ζ p)

theorem character_pow {E : Type} [Field E] [Algebra K E] [IsAlgClosure K E]
    (x : Kˣ) (n : ℕ) (g : Gal(E/K)) :
    character hz (x^n) g = (n : ZMod p) * character hz x g := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact (character_zero (E := E) hz 1).mpr ⟨1,one_pow _⟩ _
  | succ n ih =>
    rw [pow_succ,character_prod,ih,Nat.cast_succ,add_mul,one_mul]

theorem injective_pow {E : Type} [Field E] [Algebra K E] [IsAlgClosure K E]
    (x : Kˣ) (nx : ¬ ∃ y : Kˣ, y ^ p = x) :
    Function.Injective (fun d : Fin p => character (E := E) hz (x^d.val)) := by
  have n := mt (character_zero (E := E) hz x).mp nx
  push Not at n
  obtain ⟨g,hg⟩ := n
  intro i j he
  have eq : character hz (x^i.val) g = character hz (x^j.val) g := congrFun he g
  rw [character_pow,character_pow] at eq
  have ec := (ZMod.natCast_eq_natCast_iff _ _ _).mp (mul_right_cancel₀ hg eq)
  unfold Nat.ModEq at ec
  rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at ec
  exact Fin.ext ec

variable (k : Type) [Field k] [Finite k] [Algebra k K] [IsFunctionField k K]

theorem extend_support {T : Finset (FinPrime K)} {v : FinPrime K} {x y : Kˣ}
    (hx : Supported k (insert v T) x) (hy : Supported k T y) (n : ℕ) :
    Supported k (insert v T) (y*x^n) := by
  intro w hw
  rw [ord_mul,ord_pow,hx w hw,hy w (fun h => hw (Finset.mem_insert.mpr (Or.inr h))),
    mul_zero,add_zero]

theorem exponent_le {T : Finset (FinPrime K)} {v : FinPrime K}
    (hv : v ∉ T) {x : Kˣ} (hx : Supported k (insert v T) x) (pos : 0 < ord k v x)
    (hm : ∀ y : Kˣ, Supported k (insert v T) y → 0 < ord k v y → ord k v x ≤ ord k v y)
    {a b : Kˣ} (ha : Supported k T a) (hb : Supported k T b) (i j : Fin p)
    (he : character (E := AlgebraicClosure K) hz (a*x^i.val) = character hz (b*x^j.val)) :
    i ≤ j := by
  obtain ⟨y,hy⟩ := (character_zero (E := AlgebraicClosure K) hz ((a*x^i.val)/(b*x^j.val))).mp
    (fun g => by rw [character_div,he,sub_self])
  have hs : Supported k (insert v T) (y^p) := by
    rw [hy]
    exact Supported.div k (extend_support k hx ha _) (extend_support k hx hb _)
  have eq := congrArg (ord k v) hy
  rw [ord_pow,ord_div,ord_mul,ord_mul,ord_pow,ord_pow,ha v hv,hb v hv,zero_add,
    zero_add,← sub_mul] at eq
  have hp : 0 < (p : ℤ) := Int.natCast_pos.mpr (Fact.out : p.Prime).pos
  by_contra hn
  have hpos : 0 < ord k v y := pos_of_mul_pos_right
    (eq.symm ▸ (mul_pos (show 0 < (i.val : ℤ) - j.val from by omega) pos)) hp.le
  have lower := mul_le_mul_of_nonneg_left
    (hm y (Supported.pull k (Fact.out : p.Prime).pos hs) hpos) hp.le
  have upper := mul_lt_mul_of_pos_right (show (i.val : ℤ) - j.val < p from by omega) pos
  exact (not_lt_of_ge lower) (eq.trans_lt upper)

variable [Finite (Pic0 k K)]

/-- Choose units on T giving p to the power |T| different characters. -/
theorem samples (T : Finset (FinPrime K)) (hn : T.Nonempty) :
    ∃ (J : Type) (_ : Finite J) (u : J → Kˣ), Nat.card J = p^T.card ∧
      (∀ i, Supported k T (u i)) ∧
      Function.Injective (fun i => character (E := AlgebraicClosure K) hz (u i)) := by
  induction T using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hn)
  | @insert v T hv ih =>
    rw [Finset.card_insert_of_notMem hv,pow_succ]
    by_cases ht : T.Nonempty
    · obtain ⟨J,fJ,u,card,hU,inj⟩ := ih ht
      obtain ⟨x,hx,pos,hm⟩ := least_order k hv ht
      refine ⟨J × Fin p,inferInstance,fun i => u i.1 * x^i.2.val,
        by rw [Nat.card_prod,card,Nat.card_fin],fun i => extend_support k hx (hU i.1) _,?_⟩
      rintro ⟨i,d⟩ ⟨j,e⟩ h
      have de : d = e := le_antisymm
        (exponent_le hz k hv hx pos hm (hU i) (hU j) d e h)
        (exponent_le hz k hv hx pos hm (hU j) (hU i) e d h.symm)
      subst e
      have ij : i = j := inj (funext fun g => by
        have eq : character hz (u i*x^d.val) g = character hz (u j*x^d.val) g := congrFun h g
        rw [character_prod,character_prod] at eq
        exact add_right_cancel eq)
      exact congrArg (fun a => (a,d)) ij
    · obtain ⟨x,hx,nx⟩ := const_nonpower k hz
      rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      refine ⟨Fin p,inferInstance,fun d => x^d.val,by rw [Nat.card_fin,Finset.card_empty,pow_zero,
        one_mul],?_,injective_pow hz x nx⟩
      intro d w _
      exact Supported.pow k hx _ _ (Finset.notMem_empty w)

#print axioms samples
end GlobalProof.FF.Kummer
end
