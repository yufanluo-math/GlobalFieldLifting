module

public import Unconditional.GlobalNormRR

@[expose] public section


/-!
# The finite Euler product calculation

All calculations are in a ring with x^(N+1) = 0, so only finitely
many divisors and primes enter. Multiplication by one Euler factor
removes exactly the effective divisors containing the corresponding
prime. Translation by the prime supplies the bijection.
-/
noncomputable section
namespace GlobalProof.FF.Kummer.Norm
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Finset
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 125000
set_option Elab.async false

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable {B : Type} [Field B] {R : Type} [CommRing R]

abbrev atPrime (v : Place k K) : Divisor k K := Finsupp.single v 1

theorem at_nonneg (v : Place k K) : 0 ≤ atPrime v :=
  Finsupp.single_nonneg.mpr (by decide)

theorem at_le_of_ne {D : Divisor k K} (h : 0 ≤ D) {v : Place k K} (hne : D v ≠ 0) :
    atPrime v ≤ D := by
  rw [Finsupp.le_def] at h ⊢
  intro w
  have hw : 0 ≤ D w := h w
  by_cases he : w = v
  · subst w
    rw [atPrime,Finsupp.single_eq_same]
    omega
  · rw [atPrime,Finsupp.single_eq_of_ne he]
    exact hw

variable [IsFunctionField k K] (χ : Pic k K →+ Additive Bˣ)
    (f : B →+* R) (x : R)

def mass (D : Divisor k K) : B := (χ (cls D)).toMul.val

theorem mass_add (D E : Divisor k K) : mass χ (D + E) = mass χ D * mass χ E := by
  unfold mass
  rw [map_add,map_add,toMul_add,Units.val_mul]

def term (D : Divisor k K) : R := f (mass χ D) * x^(deg D).toNat

theorem term_prime (v : Place k K) : term χ f x (atPrime v) = f (mass χ (atPrime v)) * x^v.deg := by
  rw [term,atPrime,deg_single,one_mul,Int.toNat_natCast]

theorem term_add {D E : Divisor k K} (hD : 0 ≤ D) (hE : 0 ≤ E) :
    term χ f x (D + E) = term χ f x D * term χ f x E := by
  unfold term
  rw [map_add,mass_add,map_mul,Int.toNat_add (deg_nonneg hD) (deg_nonneg hE),pow_add]
  ac_rfl

variable [Finite k] (N : ℕ)

def effective : Finset (Divisor k K) :=
  (EulerGrowth.effective_finite (k := k) (K := K) N).toFinset

theorem mem_effective (D : Divisor k K) : D ∈ effective N ↔ 0 ≤ D ∧ deg D ≤ N :=
  Set.Finite.mem_toFinset _

def selected (T : Finset (Place k K)) : Finset (Divisor k K) :=
  (effective N).filter (fun D => ∀ w ∈ T, D w = 0)

theorem mem_selected (T : Finset (Place k K)) (D : Divisor k K) :
    D ∈ selected N T ↔ (0 ≤ D ∧ deg D ≤ N) ∧ ∀ w ∈ T, D w = 0 := by
  rw [selected,Finset.mem_filter,mem_effective]

theorem remove_prime (T : Finset (Place k K)) {v : Place k K} (hv : v ∉ T)
    (hx : x^(N+1) = 0) :
    (∑ D ∈ selected N T, term χ f x D) * term χ f x (atPrime v) =
      ∑ D ∈ selected N T with D v ≠ 0, term χ f x D := by
  let V := atPrime v
  let cut (D : Divisor k K) := deg (D+V) ≤ (N : ℤ)
  rw [Finset.sum_mul]
  have tr : ∑ D ∈ selected N T, term χ f x D * term χ f x V =
      ∑ D ∈ selected N T with cut D, term χ f x (D+V) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro D h
    rw [← term_add χ f x ((mem_selected N T D).mp h).1.1 (at_nonneg v)]
    split_ifs with he
    · rfl
    · unfold cut at he
      have hb : N+1 ≤ (deg (D+V)).toNat := by omega
      rw [term,pow_eq_zero_of_le hb hx,mul_zero]
  rw [tr]
  refine Finset.sum_bij' (fun D _ => D+V) (fun D _ => D-V) ?_ ?_
    (fun _ _ => add_sub_cancel_right _ _) (fun _ _ => sub_add_cancel _ _) (fun _ _ => rfl)
  · intro D h
    rw [Finset.mem_filter,mem_selected] at h ⊢
    have hd : 0 ≤ D v := Finsupp.le_def.mp h.1.1.1 v
    refine ⟨⟨⟨add_nonneg h.1.1.1 (at_nonneg v),h.2⟩,?_⟩,?_⟩
    · intro w hw
      have ne : w ≠ v := fun e => hv (e ▸ hw)
      rw [Finsupp.add_apply,h.1.2 w hw,show V = atPrime v from rfl,atPrime,Finsupp.single_eq_of_ne ne,zero_add]
    · rw [Finsupp.add_apply,show V = atPrime v from rfl,atPrime,Finsupp.single_eq_same]
      omega
  · intro D h
    rw [Finset.mem_filter,mem_selected] at h ⊢
    have hd : 0 ≤ deg V := deg_nonneg (at_nonneg v)
    refine ⟨⟨⟨sub_nonneg.mpr (at_le_of_ne h.1.1.1 h.2),?_⟩,?_⟩,?_⟩
    · rw [map_sub]
      exact (sub_le_self _ hd).trans h.1.1.2
    · intro w hw
      have ne : w ≠ v := fun e => hv (e ▸ hw)
      rw [Finsupp.sub_apply,h.1.2 w hw,show V = atPrime v from rfl,atPrime,Finsupp.single_eq_of_ne ne,sub_zero]
    · unfold cut
      rw [sub_add_cancel]
      exact h.1.1.2

theorem exclude (T : Finset (Place k K)) (hx : x^(N+1) = 0) :
    (∑ D ∈ effective N, term χ f x D) *
      (∏ v ∈ T, (1 - f (mass χ (atPrime v)) * x^v.deg)) =
      ∑ D ∈ selected N T, term χ f x D := by
  induction T using Finset.induction_on with
  | empty => simp [selected]
  | @insert v T hv ih =>
    have sel : selected N (insert v T) = (selected N T).filter (fun D => D v = 0) := by
      ext D
      simp only [Finset.mem_filter,mem_selected,Finset.forall_mem_insert]
      tauto
    rw [Finset.prod_insert hv,mul_comm (1-_),← mul_assoc,ih,← term_prime,
      mul_sub,mul_one,remove_prime χ f x N T hv hx,sel]
    exact sub_eq_iff_eq_add.mpr (Finset.sum_filter_add_sum_filter_not (selected N T) (fun D => D v = 0) (term χ f x)).symm

def primes : Finset (Place k K) := (effective N).biUnion (fun D => D.support)

theorem product_eq_one (hx : x^(N+1) = 0) :
    (∑ D ∈ effective N, term χ f x D) *
      (∏ v ∈ primes N, (1 - f (mass χ (atPrime v)) * x^v.deg)) = 1 := by
  have h : selected N (primes N) = ({0} : Finset (Divisor k K)) := by
    ext D
    rw [mem_selected,Finset.mem_singleton]
    constructor
    · rintro ⟨hD,h⟩
      apply Finsupp.ext
      intro w
      by_contra he
      exact he (h w (Finset.mem_biUnion.mpr ⟨D,(mem_effective _ _).mpr hD,
        Finsupp.mem_support_iff.mpr he⟩))
    · rintro rfl
      simp
  rw [exclude χ f x N _ hx,h,Finset.sum_singleton]
  simp [term,mass]

#print axioms product_eq_one
end GlobalProof.FF.Kummer.Norm
end
