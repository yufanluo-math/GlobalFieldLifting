module

public import Unconditional.CGDivisorDegree
public import Unconditional.BrauerPlace

@[expose] public section


/-!
# Units with prescribed support

Only finiteness of the degree-zero class group is needed. Upon
adjoining a prime v to a nonempty set of primes, take a function
with the least positive order at v. A multiple of a divisor on two
primes gives existence. Minimality detects independent p-th powers.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open GroundTheory.FunctionField
set_option maxHeartbeats 1500000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

variable (k : Type) [Field k] [Finite k] {K : Type} [Field K] [Algebra k K]
  [IsFunctionField k K]

abbrev ord (v : FinPrime K) (x : Kˣ) : ℤ := (intrinsicPrime k v).ord x.val

def Supported (T : Finset (FinPrime K)) (x : Kˣ) : Prop :=
  ∀ v ∉ T, ord k v x = 0

theorem ord_mul (v : FinPrime K) (x y : Kˣ) :
    ord k v (x*y) = ord k v x + ord k v y :=
  (intrinsicPrime k v).ord_mul x.ne_zero y.ne_zero

theorem ord_div (v : FinPrime K) (x y : Kˣ) :
    ord k v (x/y) = ord k v x - ord k v y := by
  unfold ord
  rw [Units.val_div_eq_div_val,Place.ord_div _ x.ne_zero y.ne_zero]

theorem ord_pow (v : FinPrime K) (x : Kˣ) (n : ℕ) :
    ord k v (x^n) = n * ord k v x := by
  unfold ord
  rw [Units.val_pow_eq_pow_val,Place.ord_pow]

theorem Supported.pull {T : Finset (FinPrime K)} {x : Kˣ} {n : ℕ} (hn : 0 < n)
    (hx : Supported k T (x^n)) : Supported k T x := by
  intro v hv
  have e := hx v hv
  rw [ord_pow] at e
  exact (mul_eq_zero.mp e).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

theorem Supported.pow {T : Finset (FinPrime K)} {x : Kˣ} (hx : Supported k T x)
    (n : ℕ) : Supported k T (x^n) := by
  intro v hv
  rw [ord_pow,hx v hv,mul_zero]

theorem Supported.div {T : Finset (FinPrime K)} {x y : Kˣ} (hx : Supported k T x)
    (hy : Supported k T y) : Supported k T (x/y) := by
  intro v hv
  rw [ord_div,hx v hv,hy v hv,sub_zero]

theorem const_finite : Finite {x : Kˣ // Supported k ∅ x} := by
  haveI : Finite (Divisor.L (0 : Divisor k K)) := Module.finite_of_finite k
  let f : {x : Kˣ // Supported k ∅ x} → Divisor.L (0 : Divisor k K) := fun x =>
    ⟨x.val.val,(Divisor.mem_L_iff_le x.val.ne_zero).mpr (by
      rw [add_zero,Finsupp.le_def]
      intro v
      obtain ⟨w,rfl⟩ := (Brauer.placesEquiv k K).surjective v
      exact (x.property w (Finset.notMem_empty w)).symm.le)⟩
  exact Finite.of_injective f (fun _ _ h => Subtype.ext (Units.ext (congrArg Subtype.val h)))

theorem const_nonpower {p : ℕ} [Fact p.Prime] {ζ : K} (hz : IsPrimitiveRoot ζ p) :
    ∃ x : Kˣ, Supported k ∅ x ∧ ¬ ∃ y : Kˣ, y^p = x := by
  let U := {x : Kˣ // Supported k ∅ x}
  haveI : Finite U := const_finite k
  let f : U → U := fun x => ⟨x.val ^ p,Supported.pow k x.property _⟩
  let a := (hz.isUnit (NeZero.ne _)).unit
  have ha : a^p = 1 := Units.ext ((Units.val_pow_eq_pow_val a _).trans hz.pow_eq_one)
  have h1 : Supported k ∅ (1 : Kˣ) := fun v _ => (intrinsicPrime k v).ord_one
  have hA := Supported.pull k (x := a) (Fact.out : p.Prime).pos (ha.symm ▸ h1)
  have ns : ¬ Function.Surjective f := by
    intro s
    have e : f ⟨a,hA⟩ = f ⟨1,h1⟩ := Subtype.ext (ha.trans (one_pow _).symm)
    exact hz.ne_one (Fact.out : p.Prime).one_lt
      (congrArg (fun x : U => x.val.val) ((Finite.injective_iff_surjective).mpr s e))
  change ¬ ∀ x : U, ∃ y : U, f y = x at ns
  push Not at ns
  obtain ⟨x,hx⟩ := ns
  refine ⟨x.val,x.property,?_⟩
  rintro ⟨y,hy⟩
  have hs : Supported k ∅ (y^p) := hy.symm ▸ x.property
  exact hx ⟨y,Supported.pull k (Fact.out : p.Prime).pos hs⟩ (Subtype.ext hy)

variable {k} [Finite (Pic0 k K)]

omit [Finite k] in
theorem principal_multiple (D : Divisor k K) (hd : D.deg = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ x : Kˣ, divisor x.val = n • D := by
  let q := QuotientAddGroup.mk' (principalDivisors k K)
  let d : Pic0 k K := ⟨q D,hd⟩
  have h : q (addOrderOf d • D) = 0 := by
    rw [map_nsmul]
    exact congrArg Subtype.val (addOrderOf_nsmul_eq_zero d)
  obtain ⟨x,hx⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
  exact ⟨addOrderOf d,addOrderOf_pos _,x.toMul,hx⟩

variable (k)
open scoped Classical

theorem two_primes {T : Finset (FinPrime K)} {v : FinPrime K}
    (hv : v ∉ T) (ht : T.Nonempty) :
    ∃ x : Kˣ, Supported k (insert v T) x ∧ 0 < ord k v x := by
  obtain ⟨w,hw⟩ := ht
  let a := intrinsicPrime k v
  let b := intrinsicPrime k w
  have ab : b ≠ a := fun h => hv ((show w = v from (Brauer.placesEquiv k K).injective h) ▸ hw)
  let D : Divisor k K := Finsupp.single a (b.deg : ℤ) - Finsupp.single b (a.deg : ℤ)
  have hd : D.deg = 0 := by
    rw [show D = _ from rfl,map_sub,Divisor.deg_single,Divisor.deg_single,mul_comm,sub_self]
  obtain ⟨n,hn,x,hx⟩ := principal_multiple D hd
  have at' (u : FinPrime K) : ord k u x = (n : ℤ) * D (intrinsicPrime k u) := by
    change divisor x.val (intrinsicPrime k u) = _
    rw [hx,Finsupp.smul_apply,nsmul_eq_mul]
  refine ⟨x,?_,?_⟩
  · intro u hu
    have ne : a ≠ intrinsicPrime k u := by
      intro e
      have eq : v = u := (Brauer.placesEquiv k K).injective e
      exact hu (Finset.mem_insert.mpr (Or.inl eq.symm))
    have nw : b ≠ intrinsicPrime k u := by
      intro e
      have eq : w = u := (Brauer.placesEquiv k K).injective e
      exact hu (Finset.mem_insert.mpr (Or.inr (eq ▸ hw)))
    rw [at']
    simp only [D,Finsupp.sub_apply,Finsupp.single_eq_of_ne (Ne.symm ne),
      Finsupp.single_eq_of_ne (Ne.symm nw),sub_zero,mul_zero]
  · rw [at']
    change 0 < (n : ℤ) * D a
    simp only [D,Finsupp.sub_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne (Ne.symm ab),
      sub_zero]
    exact mul_pos (Int.natCast_pos.mpr hn) (Int.natCast_pos.mpr b.deg_pos)

theorem least_order {T : Finset (FinPrime K)} {v : FinPrime K}
    (hv : v ∉ T) (ht : T.Nonempty) :
    ∃ x : Kˣ, Supported k (insert v T) x ∧ 0 < ord k v x ∧
      ∀ y : Kˣ, Supported k (insert v T) y → 0 < ord k v y → ord k v x ≤ ord k v y := by
  have h : ∃ m : ℕ, ∃ x : Kˣ, Supported k (insert v T) x ∧ 0 < ord k v x ∧
      (ord k v x).toNat = m := by
    obtain ⟨x,hx,e⟩ := two_primes k hv ht
    exact ⟨_,x,hx,e,rfl⟩
  obtain ⟨x,hx,pos,e⟩ := Nat.find_spec h
  refine ⟨x,hx,pos,?_⟩
  intro y hy q
  have le := Nat.find_min' h (m := (ord k v y).toNat) ⟨y,hy,q,rfl⟩
  omega

end GlobalProof.FF.Kummer
end
