module

public import Unconditional.GlobalHigh
public import GlobalProof.LimInputs
public import GlobalProof.CompactGalois

@[expose] public section


/-! The degree two inputs. Ordinary vanishing is derived from global Euler. -/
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

open GlobalProof.FF.GlobalLong

structure Facts (L : ∀ a : Point K, LocalModel a)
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

namespace Facts
variable (h : Facts L r) (c : Cross K p) (S : Finset (FinPrime K)) (hn : S.Nonempty)

omit [Fact p.Prime] in
theorem compact : CompactSpace ((Y).group S) := by
  let : CompactSpace Γ := ag_compact K
  exact ((Y).quotient S).surjective.compactSpace ((Y).quotient S).continuous

include h c hn
theorem allEuler (j : ℕ) : AllEuler ((Y).group S) ℤ (p^j) := by
  intro A fin kill
  obtain ⟨h₁,eq⟩ := h.globalEuler S hn A j fin kill (eligible S A c hn j fin kill)
  exact ⟨fin,h₁,eq⟩

theorem high : IntVanish ((Y).group S) p := by
  letI := compact S
  intro A j fin kill _ _ ht
  exact (h.allEuler c S hn j).vanish A fin kill ht

omit hn in
theorem localAllEuler (v : FinPrime K) (j : ℕ) : AllEuler (localGroup v) ℤ (p^j) := by
  intro A fin kill
  obtain ⟨h₂,eq⟩ := h.localEuler v A j fin kill (away c v) (order_local c v j fin kill)
  refine ⟨fin,Nat.finite_of_card_ne_zero ?_,eq⟩
  rw [eq]
  exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne'

#print axioms high
end Facts
end GlobalProof.FF.Lim
end
