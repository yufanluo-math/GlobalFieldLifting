module

public import GlobalProof.LimTheory
public import GlobalProof.LimHypotheses

@[expose] public section


/-!
# Duality in the coordinates of the cited theorems

Every call in this module checks the order of the finite module, the
set of primes and, when dual coefficients occur, the identification of
the evaluation map with the actual Cartier dual. Neither a formula for
the value on an arbitrary primitive nor a change of cone convention is
an external hypothesis.
-/
noncomputable section
namespace GlobalProof.FF.Lim
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Moving.Number
open NewProof.Selmer.Standard.Compact GlobalProof.FF.Normalize
open ValuativeRel
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  {L : ∀ a : Point K, LocalModel a}
  {r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K
local notation "loc[" S "," f "]" => place (Y) S f
local notation "hc[" S "," f "]" => NewProof.Selmer.Standard.continuous (Y) S f
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

/-- The two degrees of Lim's theorem and the local and global
arithmetic facts required from class field theory and Milne. -/
structure Arithmetic (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) : Prop where
  data : ∃ β : Invariants L,
    (∀ a, Function.Injective (β a)) ∧
    (∀ a, ∀ j : ℕ, 0 < j → UnramifiedRule (β a) (p^j)) ∧
    (∀ (v : FinPrime K) (T B : Selmer.Action ℤ (localGroup v)) (j : ℕ)
      (e : FiniteDual T B ((ε).comp ((Y).loc v)) j),
      residueChar v ≠ p → IsUnit (Nat.card T.M : v.val) →
      IsCartier r e (MonoidHom.id (localGroup v)) ((Y).loc v) →
      ∃ t : T.H1 →+ B.H1 →+ RationalCircle, Function.Injective t.flip ∧
        ∀ (x : T.cycles) (y : B.cycles),
          t (T.cl x) (B.cl y) = trace L r β (base v) 1 (cup e x y)) ∧
    (∀ S : Finset (FinPrime K), S.Nonempty →
      ∀ (V : Type) [Fintype V] (a : V → Point K),
        Function.Injective (fun i => (a i).v) → (∀ v, v ∈ S ↔ ∃ i, (a i).v = v) →
      ∀ (f : V → Γ) (l : ∀ i, D (a i) →* (Y).group S) (hl : ∀ i, Continuous (l i)),
        (∀ i x, l i x = (Y).proj S (f i * x.val * (f i)⁻¹)) →
      ∀ (χ : (Y).group S →* ℤ_[p]ˣ) (cχ : Continuous χ), χ.comp ((Y).proj S) = ε →
      ∀ (T B : Selmer.Action ℤ ((Y).group S)) (j : ℕ) (e : FiniteDual T B χ j),
        Eligible S T p → Eligible S B p → IsCartier r e ((Y).proj S) (MonoidHom.id Γ) →
      ∀ [TopologicalSpace T.M] [DiscreteTopology T.M]
        (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2)),
        Nonempty (Duality l hl (fun i => trace L r β (a i) (f i)) T B ht cχ e))
  localEuler : ∀ (v : FinPrime K) (T : Selmer.Action ℤ (localGroup v)) (j : ℕ),
    Finite T.M → (∀ x : T.M, p^j • x = 0) →
    residueChar v ≠ p → IsUnit (Nat.card T.M : v.val) →
    Finite T.H2 ∧ Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0
  globalEuler : ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (T : Selmer.Action ℤ ((Y).group S)) (j : ℕ), Finite T.M → (∀ x : T.M, p^j • x = 0) →
    Eligible S T p → Finite T.H1 ∧ Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0
  compactThree : ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (f : FinPrime K → Γ) (χ : (Y).group S →* ℤ_[p]ˣ), χ.comp ((Y).proj S) = ε →
    ∀ (T B : Selmer.Action ℤ ((Y).group S)) (j : ℕ) (e : FiniteDual T B χ j),
      Eligible S T p → Eligible S B p → IsCartier r e ((Y).proj S) (MonoidHom.id Γ) →
    ∀ [TopologicalSpace T.M] [DiscreteTopology T.M]
      (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2)),
      Nonempty (H3 loc[S,f] hc[S,f] T ht ≃+ Char B.H0)
  high : ∀ S : Finset (FinPrime K), S.Nonempty →
    ∀ (T : Selmer.Action ℤ ((Y).group S)) (j : ℕ), Finite T.M → (∀ x : T.M, p^j • x = 0) →
    Eligible S T p →
    ∀ [TopologicalSpace T.M] [DiscreteTopology T.M]
      (ht : Continuous (fun x : (Y).group S × T.M => T.act x.1 x.2)), FFH3Zero T ht

/-- Forget scalar structure before specializing to the integer ring. -/
def compareAdd {R Q : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    {V : Type} {H : V → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] (l : ∀ i, H i →* Q) (hl : ∀ i, Continuous (l i))
    (T : Selmer.Action R Q) [TopologicalSpace T.M] [DiscreteTopology T.M]
    (ht : Continuous (fun x : Q × T.M => T.act x.1 x.2)) :
    compactH3 l hl T ht ≃+ H3 l hl T ht :=
  (compare l hl T ht).toAddEquiv

theorem Arithmetic.reduced (h : Arithmetic L r) (c : Cross K p) : Reduced L r := by
  obtain ⟨β,inj,rule,tate,du⟩ := h.data
  refine {
    data := ⟨β,inj,rule,?_,?_⟩
    localEuler := fun v T j fin kill => h.localEuler v T j fin kill (away c v)
      (order_local c v j fin kill)
    globalEuler := fun S hn T j fin kill => h.globalEuler S hn T j fin kill
      (eligible S T c hn j fin kill)
    compactThree := ?_
    high := fun S hn T j fin kill => h.high S hn T j fin kill (eligible S T c hn j fin kill)
  }
  · intro v T B j e
    exact tate v T B j e (away c v) (order_local c v j e.finiteT e.torsionT)
      (isCartier r e (MonoidHom.id (localGroup v)) ((Y).loc v) c (MonoidHom.ext fun _ => rfl))
  · intro S hn V _ a injv cover f l hl eq χ hχ T B j e top disc ht
    have cont : Continuous χ := by
      apply ((Y).quotient S).continuous_iff.mpr
      change Continuous (χ.comp ((Y).proj S))
      rw [hχ]
      exact cyclotomicCharacter.continuous p K (AlgebraicClosure K)
    obtain ⟨w⟩ := du S hn V a injv cover f l hl eq χ cont hχ T B j e
      (eligible S T c hn j e.finiteT e.torsionT) (eligible S B c hn j e.finiteD e.torsionD)
      (isCartier r e ((Y).proj S) (MonoidHom.id Γ) c hχ) ht
    exact ⟨Duality.additive l hl _ T B ht cont e w⟩
  · intro S hn f χ hχ T B j e top disc ht
    obtain ⟨q⟩ := h.compactThree S hn f χ hχ T B j e
      (eligible S T c hn j e.finiteT e.torsionT) (eligible S B c hn j e.finiteD e.torsionD)
      (isCartier r e ((Y).proj S) (MonoidHom.id Γ) c hχ) ht
    exact ⟨(compareAdd loc[S,f] hc[S,f] T ht).trans q⟩

#print axioms Arithmetic.reduced
end GlobalProof.FF.Lim
end
