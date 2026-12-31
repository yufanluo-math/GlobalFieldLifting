module

public import NewProof.SelmerDrop
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The balance formula and finite descent

The ambient spaces of classes may change with the support. A prime
extension supplies the local tests, evaluation ideals, reciprocity and
the identification by inflation. No numerical decrease is supplied.
-/

noncomputable section
namespace NewProof.Selmer

variable {R : Type*} [CommRing R]
  {X Y : Type*} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]

lemma layer_zero_iff [Finite X] (π : R) (m : ℕ) (F : Submodule R X) :
    len R (layer π m F) = 0 ↔ ∀ x ∈ F, π ^ m • x = 0 := by
  constructor
  · intro h x hx
    have ht : Module.length R (layer π m F) ≠ ⊤ := Module.length_ne_top
    have hz := (ENat.natCast_toNat ht).symm
    unfold len at h
    rw [h, Nat.cast_zero] at hz
    have : Subsingleton (layer π m F) := Module.length_eq_zero_iff.mp hz
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨π ^ m • x, x, hx, rfl⟩ : layer π m F) 0)
  · intro h
    have e : layer π m F = ⊥ := by
      refine le_bot_iff.mp ?_
      rintro _ ⟨x, hx, rfl⟩
      exact h x hx
    rw [e]
    simp [len]

/-- The archimedean and p-adic terms in Greenberg–Wiles. Here a v, b v
are the multiplicities for the real involution. -/
theorem signature_sum {P V : Type*} [Fintype P] [Fintype V]
    (d r₂ j : ℕ) (degree : P → ℕ) (a b : V → ℕ)
    (signature : ∑ p, degree p = Fintype.card V + 2 * r₂) :
    (∑ p, (j : ℤ) * degree p * d) +
      (∑ v, (j : ℤ) * (2 * (a v : ℤ) * b v - d)) - (j : ℤ) * d * r₂ =
      (j : ℤ) * (r₂ * d + ∑ v, 2 * (a v : ℤ) * b v) := by
  have sum : ∑ p, (degree p : ℤ) = (Fintype.card V : ℤ) + 2 * r₂ := by
    exact_mod_cast signature
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The terms HA, HB are ordinary global invariant lengths. Their
stability identifies the constants at these two widths. -/
theorem balance (π : R) (m κ HA HB : ℕ)
    (A : Submodule R X) (B : Submodule R Y) (prevA prevB : ℕ)
    (hA : len R (layer π m A) + prevA = len R A)
    (hB : len R (layer π m B) + prevB = len R B)
    (lower : (prevA : ℤ) - prevB = (HA : ℤ) - HB + (m : ℤ) * κ)
    (upper : (len R A : ℤ) - len R B = (HA : ℤ) - HB + ((m : ℤ) + 1) * κ) :
    len R (layer π m A) = len R (layer π m B) + κ := by
  rw [add_mul, one_mul] at upper
  omega

lemma simultaneous_classes [Finite X] [Finite Y] (π : R) (m κ : ℕ)
    (A : Submodule R X) (B : Submodule R Y)
    (bal : len R (layer π m A) = len R (layer π m B) + κ)
    (live : ¬ ∀ y ∈ B, π ^ m • y = 0) :
    ∃ x ∈ A, π ^ m • x ≠ 0 ∧ ∃ y ∈ B, π ^ m • y ≠ 0 := by
  have hn := mt (layer_zero_iff π m B).mp live
  have hp : ¬ ∀ x ∈ A, π ^ m • x = 0 := by
    rw [← layer_zero_iff]
    omega
  push Not at hp live
  obtain ⟨x, hx, hx'⟩ := hp
  exact ⟨x, hx, hx', live⟩

section Step

variable {Y' T Q : Type*} [AddCommGroup Y'] [Module R Y']
  [AddCommGroup T] [Module R T] [AddCommGroup Q]

/-- Data for the chosen prime. Inflation compares the old global
cohomology to the enlarged one. The final two equalities specify the
actual ideals of the two evaluations, with separate exponents. -/
def PrimeExtension (π : R) (W C : ℕ) (T Q : Type*) [AddCommGroup T] [Module R T]
    [AddCommGroup Q] (A : Submodule R X) (B : Submodule R Y) (B' : Submodule R Y') : Prop :=
  ∃ (D : LocalTests R (Coeff π W) T Y' Q) (infl : Y →ₗ[R] Y') (loc : X →ₗ[R] T),
    Function.Injective infl ∧ B.map infl = D.old ∧ B' = D.fresh ∧
    (∀ x ∈ A, ∀ y ∈ D.fresh, D.frob y (loc x) = 0) ∧
    ∃ u ≤ C, ∃ v ≤ C, A.map (D.alpha.comp loc) = layer π u ⊤ ∧
      D.old.map D.eval = layer π v ⊤

variable [IsDomain R] [IsDiscreteValuationRing R]
  {π : R} {W C : ℕ} [Finite (Coeff π W)]

lemma PrimeExtension.decrease [Finite Y'] (hπ : Irreducible π) (hW : 2 * C < W)
    (trace : Coeff π W ≃+ (Coeff π W →+ Q))
    (bal : ∀ (r : R) a b, trace (r • a) b = trace a (r • b))
    {A : Submodule R X} {B : Submodule R Y} {B' : Submodule R Y'}
    (h : PrimeExtension π W C T Q A B B') :
    len R B' + (W - 2 * C) ≤ len R B := by
  obtain ⟨D, infl, loc, inj, old, fresh, reci, u, hu, v, hv, img, img'⟩ := h
  have drop := (strict_drop hπ D trace bal A loc reci (show u + v < W by omega) img img').2.2
  have e : len R B = len R D.old := by
    rw [← old]
    exact congrArg ENat.toNat (Submodule.equivMapOfInjective infl inj B).length_eq
  rw [fresh, e]
  omega

/-- The terminal support is finite and adds at most the initial dual
length divided by the uniform decrease. It is only the last layer
that is asserted to vanish. -/
theorem finite_descent {State Place : Type*} [DecidableEq Place]
    {H K : State → Type*} [∀ s, AddCommGroup (H s)] [∀ s, Module R (H s)]
    [∀ s, AddCommGroup (K s)] [∀ s, Module R (K s)]
    [∀ s, Finite (H s)] [∀ s, Finite (K s)]
    (support : State → Finset Place)
    (A : ∀ s, Submodule R (H s)) (B : ∀ s, Submodule R (K s))
    (hπ : Irreducible π) (hW : 2 * C < W)
    (trace : Coeff π W ≃+ (Coeff π W →+ Q))
    (bal : ∀ (r : R) a b, trace (r • a) b = trace a (r • b))
    (κ : ℕ)
    (growth : ∀ s, len R (layer π (W - 1) (A s)) = len R (layer π (W - 1) (B s)) + κ)
    (prime : ∀ s, ∀ x ∈ A s, π ^ (W - 1) • x ≠ 0 →
      ∀ y ∈ B s, π ^ (W - 1) • y ≠ 0 →
      ∃ q ∉ support s, ∃ t, support t = insert q (support s) ∧
        PrimeExtension π W C T Q (A s) (B s) (B t))
    (start : State) :
    ∃ t, support start ⊆ support t ∧ (∀ y ∈ B t, π ^ (W - 1) • y = 0) ∧
      ((support t).card - (support start).card) * (W - 2 * C) + len R (B t) ≤ len R (B start) := by
  by_cases stop : ∀ y ∈ B start, π ^ (W - 1) • y = 0
  · exact ⟨start, Finset.Subset.refl _, stop, by simp⟩
  obtain ⟨x, hx, ex, y, hy, ey⟩ :=
    simultaneous_classes π _ κ (A start) (B start) (growth start) stop
  obtain ⟨q, hq, next, hs, he⟩ := prime start x hx ex y hy ey
  have drop := he.decrease hπ hW trace bal
  have lt : len R (B next) < len R (B start) := by omega
  obtain ⟨t, sub, killed, count⟩ := finite_descent support A B hπ hW trace bal κ growth prime next
  have sub' : support start ⊆ support next := by
    rw [hs]
    exact Finset.subset_insert _ _
  refine ⟨t, sub'.trans sub, killed, ?_⟩
  have add := Finset.card_le_card sub
  have each : (support next).card = (support start).card + 1 := by
    rw [hs, Finset.card_insert_of_notMem hq]
  rw [show (support t).card - (support start).card =
    (support t).card - (support next).card + 1 by omega, Nat.add_mul, Nat.one_mul]
  omega
termination_by len R (B start)

end Step

#print axioms signature_sum
#print axioms balance
#print axioms finite_descent
end NewProof.Selmer
