module
public import Mathlib

public import Unconditional.EulerJordanCycles

@[expose] public section


/-!
# Nonnegativity of the Euler characteristic

A tower of cyclic quotients of order pᵇ provides the bound in terms
of the number of continuous crossed homomorphisms on each kernel.
Exponential growth in b is already sufficient.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof.Selmer
set_option maxRecDepth 11000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000
set_option Elab.async false

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T : Action R G)

theorem trivial_layer (h : Subsingleton T.M) : Small T ∧ ratio T = 1 := by
  haveI : Subsingleton T.cycles := inferInstance
  haveI : Subsingleton T.Z2 := inferInstance
  haveI : Subsingleton T.H2 := inferInstance
  refine ⟨⟨inferInstance,inferInstance,inferInstance⟩,?_⟩
  rw [ratio,Nat.card_of_subsingleton (0 : T.cycles),Nat.card_of_subsingleton (0 : T.H2),
    Nat.card_of_subsingleton (0 : T.M),Nat.cast_one,one_mul,div_one]

variable {N : ℕ} [NeZero N] (q : G →* Multiplicative (ZMod N)) (hq : IsLocallyConstant q)

theorem bound_layer (hT : Small T) (n : ℕ)
    (period : ∀ i ≤ n, block R T.M i ^ N = 1) :
    Small (layer T q hq (period n le_rfl)) ∧
      ratio T ^ n ≤ ratio (layer T q hq (period n le_rfl)) := by
  induction n with
  | zero =>
    obtain ⟨f,h⟩ := trivial_layer (layer T q hq (period 0 le_rfl))
      (show Subsingleton (Fin 0 → T.M) from inferInstance)
    exact ⟨f,by rw [h,pow_zero]⟩
  | succ n ih =>
    have ex := layer_exact T q hq (period _ le_rfl) (period n (Nat.le_succ n))
    obtain ⟨hc,hi⟩ := ih (fun i h => period i (h.trans (Nat.le_succ n)))
    refine ⟨small_extension ex hT hc,?_⟩
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hi hT.ratio_pos.le).trans (ratio_mul_le ex hT hc)

include hq in
theorem bound_quotient (hT : Small T) {σ : G} (hσ : (q σ).toAdd = 1)
    (fh : Finite (T.restrict q.ker.subtype continuous_subtype_val).cycles)
    {n : ℕ} (period : ∀ i ≤ n+1, block R T.M i ^ N = 1) :
    ratio T ^ (n+1) ≤ (Nat.card (T.restrict q.ker.subtype continuous_subtype_val).cycles : ℚ) := by
  obtain ⟨hb,h⟩ := bound_layer T q hq hT _ period
  let B := layer T q hq (period _ le_rfl)
  haveI : Finite B.M := hb.fin
  haveI : Finite B.H2 := hb.fin2
  have h2 : 0 < Nat.card B.H2 := Nat.card_pos
  have hm : 0 < Nat.card B.M := Nat.card_pos
  apply le_trans h
  change (Nat.card B.cycles : ℚ) / ((Nat.card B.H2 : ℚ) * Nat.card B.M) ≤ _
  rw [div_le_iff₀ (mul_pos (Nat.cast_pos.mpr h2) (Nat.cast_pos.mpr hm))]
  norm_cast
  apply le_trans (card_record q hσ T hq (period _ le_rfl) hT.fin fh)
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h2)

theorem exponential_bound {p : ℕ} (hp : p.Prime) {r : ℚ} (hr : 1 < r) (A : ℚ) (hA : 1 ≤ A) :
    ∃ a : ℕ, A^(a+1) < r^(p^a) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt A hr
  have hs (n : ℕ) (h : 5 ≤ n) : n*(n+1) ≤ p^n := by
    induction n, h using Nat.le_induction with
    | base => exact le_trans (by decide : 5*(5+1) ≤ 2^5) (Nat.pow_le_pow_left hp.two_le _)
    | succ n hn ih =>
      rw [pow_succ]
      exact le_trans (show (n+1)*(n+1+1) ≤ n*(n+1)*2 by nlinarith)
        (Nat.mul_le_mul ih hp.two_le)
  refine ⟨k+5,?_⟩
  have hm : k*(k+5+1) ≤ p^(k+5) :=
    le_trans (Nat.mul_le_mul_right _ (show k ≤ k+5 by omega)) (hs _ (by omega))
  apply lt_of_lt_of_le _ (pow_le_pow_right₀ hr.le hm)
  rw [pow_mul]
  exact pow_lt_pow_left₀ hk (by linarith) (Nat.succ_ne_zero _)

variable {p j : ℕ} [Fact p.Prime]

def Slow (T : Action R G) (p : ℕ) : Prop :=
  ∃ A : ℕ, 1 ≤ A ∧ ∀ b : ℕ, ∃ q : G →* Multiplicative (ZMod (p^b)),
    IsLocallyConstant q ∧ (∃ σ, (q σ).toAdd = 1) ∧
    Finite (T.restrict q.ker.subtype continuous_subtype_val).cycles ∧
    Nat.card (T.restrict q.ker.subtype continuous_subtype_val).cycles ≤ A^(b+1)

theorem lower (hT : Small T) (kill : ∀ x : T.M, p^j • x = 0) (s : Slow T p) :
    ratio T ≤ 1 := by
  obtain ⟨A,hA,q⟩ := s
  by_contra! hr
  obtain ⟨a,ha⟩ := exponential_bound (Fact.out : p.Prime) hr ((A : ℚ)^(j+1))
    (one_le_pow₀ (by exact_mod_cast hA))
  obtain ⟨q,hq,⟨σ,hσ⟩,fh,hb⟩ := q (a+j)
  have per (i : ℕ) (hi : i ≤ p^a) : block R T.M i ^ (p^(a+j)) = 1 :=
    block_pow R T.M (Fact.out : p.Prime) kill hi
  have h : ratio T ^ (p^a) ≤
      (Nat.card (T.restrict q.ker.subtype continuous_subtype_val).cycles : ℚ) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero a (Fact.out : p.Prime).ne_zero)
    rw [hn] at per ⊢
    exact bound_quotient T q hq hT hσ fh per
  apply ha.not_ge
  rw [← pow_mul]
  apply le_trans h
  exact_mod_cast le_trans hb (Nat.pow_le_pow_right hA (show a+j+1 ≤ (j+1)*(a+1) by nlinarith))

#print axioms bound_quotient
#print axioms lower
end GlobalProof.FF.EulerGrowth
end
