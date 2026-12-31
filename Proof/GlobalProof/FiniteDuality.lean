module

public import GlobalProof.FiniteDualityIntegers

@[expose] public section


/-!
# Finite duality on one geometric choice of completions and roots

Only abelian groups carrying their canonical ℤ-module structure occur in
the cohomological hypotheses. The local Tate pairing uses only the
original embedding, and the compact pairing is merely additive.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open ValuativeRel
set_option maxRecDepth 11000
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 120000

open NewProof.Selmer.Standard.Compact
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {L : ∀ a : Point K, LocalModel a}
  {r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "loc[" S "," f "]" => place (Y) S f
local notation "hc[" S "," f "]" => NewProof.Selmer.Standard.continuous (Y) S f
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

/-- Standard cohomological facts only for finite p-primary abelian groups.
The given family of local comparisons is fixed before the hypotheses. -/
structure Reduced (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) : Prop where
  data : ∃ β : Invariants L,
    (∀ a, Function.Injective (β a)) ∧
    (∀ a, ∀ j : ℕ, 0 < j → UnramifiedRule (β a) (p^j)) ∧
    (∀ v, TateCup (localGroup v) ℤ ((ε).comp ((Y).loc v)) (trace L r β (base v) 1)) ∧
    (∀ S : Finset (FinPrime K), S.Nonempty →
      ∀ (V : Type) [Fintype V] (a : V → Point K),
        Function.Injective (fun i => (a i).v) → (∀ v, v ∈ S ↔ ∃ i, (a i).v = v) →
      ∀ (f : V → Γ) (l : ∀ i, D (a i) →* (Y).group S) (hl : ∀ i, Continuous (l i)),
        (∀ i x, l i x = (Y).proj S (f i * x.val * (f i)⁻¹)) →
      ∀ χ : (Y).group S →* ℤ_[p]ˣ, χ.comp ((Y).proj S) = ε →
        AdditiveCups l hl (fun i => trace L r β (a i) (f i)) ℤ χ)
  localEuler : ∀ (v : FinPrime K) (T : Selmer.Action ℤ (localGroup v)) (j : ℕ),
    Finite T.M → (∀ x : T.M, p^j • x = 0) →
    Finite T.H2 ∧ Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0
  globalEuler : ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (T : Selmer.Action ℤ ((Y).group S)) (j : ℕ), Finite T.M → (∀ x : T.M, p^j • x = 0) →
    Finite T.H1 ∧ Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0
  compactThree : ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (f : FinPrime K → Γ) (χ : (Y).group S →* ℤ_[p]ˣ), χ.comp ((Y).proj S) = ε →
    ∀ (T D : Selmer.Action ℤ ((Y).group S)) (j : ℕ), FiniteDual T D χ j →
    ∀ [TopologicalSpace T.M] [DiscreteTopology T.M]
      (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2)),
      Nonempty (compactH3 loc[S,f] hc[S,f] T ht ≃+ Char D.H0)
  high : ∀ S : Finset (FinPrime K), S.Nonempty → IntVanish ((Y).group S) p

theorem Reduced.common (h : Reduced L r) (c : Cross K p) :
    ∃ β : Invariants L, (∀ a, Function.Injective (β a)) ∧
    (∀ a, ∀ j : ℕ, 0 < j → UnramifiedRule (β a) (p^j)) ∧
    ∀ (R : Type) [CommRing R], Scalar.Common p (trace L r β) R := by
  obtain ⟨β,inj,rule,locT,cupT⟩ := h.data
  refine ⟨β,inj,rule,?_⟩
  intro R _
  refine {
    finite := ?_
    localEuler := fun v T j fin kill => h.localEuler v (asInt T) j fin kill
    globalEuler := fun S hn T j fin kill => (h.globalEuler S hn (asInt T) j fin kill).2
    tate := ?_
    cup := ?_
    compactThree := ?_
    high := fun S hn => int_vanish (h.high S hn) R
  }
  · intro S hn T j fin kill
    obtain ⟨h1,e⟩ := h.globalEuler S hn (asInt T) j fin kill
    refine ⟨h1,Nat.finite_of_card_ne_zero ?_⟩
    intro h2
    have h2' : Nat.card (asInt T).H2 = 0 := h2
    rw [h2',zero_mul] at e
    exact (Nat.card_pos (α := (asInt T).H1)).ne' e
  · intro v g
    exact tate (L (base v)).comparison c r (β (base v)) (int_tate (locT v)) g
  · intro S hn V _ a injv cover f l hl eq χ hχ
    have hc : Continuous χ := by
      apply ((Y).quotient S).continuous_iff.mpr
      change Continuous (χ.comp ((Y).proj S))
      rw [hχ]
      exact cyclotomicCharacter.continuous p K (AlgebraicClosure K)
    exact toCupTheorem l hl _ (int_cup l hl _ (cupT S hn V a injv cover f l hl eq χ hχ))
      hc (int_vanish (h.high S hn))
  · intro S hn f χ hχ T D j e top disc ht
    exact @h.compactThree S hn f χ hχ (asInt T) (asInt D) j (asIntDual e) top disc ht

theorem Reduced.theorems (h : Reduced L r) (c : Cross K p) : Theorems L r := h.common c

theorem Reduced.standard (h : Reduced L r) (c : Cross K p) : Standard K p :=
  ⟨L,r,h.theorems c⟩

theorem Reduced.frame (h : Reduced L r) (F₀ : Type) [Field F₀] [Finite F₀]
    [Algebra (RatFunc F₀) K] [FunctionField F₀ K] (c : Cross K p) :
    ∃ M : Frame K, Scalar.Arithmetic M p := Normalize.frame F₀ c L r (h.theorems c)

#print axioms Reduced.common
#print axioms Reduced.theorems
#print axioms Reduced.frame
#check Reduced.frame
end GlobalProof.FF.Normalize
end
