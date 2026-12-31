module

public import NewProof.DiagonalPullback
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The top coefficient and field trace

The trace-zero test uses every multiple of a diagonal difference.
Neither the rank nor the degree of the residue field is inverted.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix PowerSeries
variable {k n : Type*} [Field k] [DecidableEq n] [Fintype n]
  {p w : ℕ} [Fact p.Prime] [Algebra (ZMod p) k]

def topCoeff (k : Type*) [Field k] {w : ℕ} (hw : 0 < w) : Level k w →+ k :=
  QuotientAddGroup.lift ((Ideal.span {(X : k⟦X⟧)})^w).toAddSubgroup
    (coeff (w-1)).toAddMonoidHom (by
      intro f hf
      change f ∈ (Ideal.span {X})^w at hf
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff] at hf
      exact hf (w-1) (by omega))

def topTrace (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    {w : ℕ} (hw : 0 < w) : Level k w →+ ZMod p :=
  (Algebra.trace (ZMod p) k).toAddMonoidHom.comp (topCoeff k hw)

theorem topTrace_mk (hw : 0 < w) (f : k⟦X⟧) :
    topTrace k p hw (level k w f) = Algebra.trace (ZMod p) k (coeff (w-1) f) := rfl

variable [Finite k]

theorem topTrace_separates (hw : 0 < w) (a : Level k w)
    (h : ∀ b, topTrace k p hw (b*a) = 0) : a = 0 := by
  obtain ⟨f,rfl⟩ := (show Function.Surjective (level k w) from Ideal.Quotient.mk_surjective) a
  apply RingHom.mem_ker.mp
  rw [level_ker, Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro j hj
  by_contra hn
  obtain ⟨c,hc⟩ := Algebra.trace_surjective (ZMod p) k 1
  let b := c / coeff j f
  let d := w - 1 - j
  have ht := h (level k w (C b * X^d))
  rw [← map_mul, topTrace_mk, mul_right_comm, coeff_mul_X_pow',
    if_pos (show d ≤ w-1 by unfold d; omega),
    show w-1-d = j by unfold d; omega, coeff_C_mul, show b * coeff j f = c from
      div_mul_cancel₀ c hn, hc] at ht
  exact one_ne_zero ht

def PairZero (hw : 0 < w) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) k]
    (Y : Matrix n n (Level k w)) : Prop :=
  ∀ D : Matrix n n (Level k w), (∀ i j, i ≠ j → D i j = 0) → D.trace = 0 →
    topTrace k p hw (D*Y).trace = 0

theorem PairZero.equal {hw : 0 < w} {Y : Matrix n n (Level k w)}
    (h : PairZero hw p Y) (i j : n) : Y i i = Y j j := by
  apply sub_eq_zero.mp
  apply topTrace_separates (p := p) hw
  intro b
  have hd : ∀ a c, a ≠ c → (single i i b - single j j b) a c = 0 := by
    intro a c hac
    have hn (l : n) : ¬ (l = a ∧ l = c) := fun e => hac (e.1.symm.trans e.2)
    simp [hn]
  have ht := h (single i i b - single j j b) hd (by simp)
  rwa [Matrix.sub_mul, trace_sub, trace_single_mul, trace_single_mul, smul_eq_mul,
    smul_eq_mul, ← mul_sub] at ht

theorem off_trace {S : Type*} [CommRing S] (b : S) {i j : n} (h : i ≠ j) :
    (single i j b).trace = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  change single i j b x x = 0
  simp [show ¬ (i = x ∧ j = x) from fun e => h (e.1.trans e.2.symm)]

theorem scalar_of_annihilator {hw : 0 < w} {Y : Matrix n n (Level k w)}
    (h : ∀ D : Matrix n n (Level k w), D.trace = 0 → topTrace k p hw (D*Y).trace = 0) :
    Congr Y 0 := by
  have hp : PairZero hw p Y := fun D _ => h D
  apply Congr.zero_of_entries Y
  · intro i j hij
    apply topTrace_separates (p := p) hw
    intro a
    simpa only [trace_single_mul, smul_eq_mul] using h (single j i a) (off_trace a hij.symm)
  exact hp.equal

#print axioms scalar_of_annihilator
end NewProof.Diagonal
