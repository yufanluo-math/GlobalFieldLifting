module

public import Unconditional.BrauerEulerPoint
public import Unconditional.GlobalLocal

@[expose] public section


/-!
# The local order identity over a function field

The local Euler formula and the pairing H²(B) × H⁰(T) give the
local product that occurs in the compact pairing calculation.
-/

noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof NewProof.Selmer NewProof.Selmer.Standard NewProof.Selmer.Standard.Compact
open GlobalProof.FF.GlobalLong
open LiftingAudit.FiniteSelmerExactCount
set_option maxRecDepth 15000
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 210000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false


variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
  (L : ∀ a : Point K, LocalModel a)
  (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) (c : Cross K p)
  {V Q : Type} [Fintype V] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (a : V → Point K) (f : V → Gal(AlgebraicClosure K/K))
  (l : ∀ i, D (a i) →* Q) (hl : ∀ i, Continuous (l i))
  (χ : Q →* ℤ_[p]ˣ)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
local notation "invs" => fun i => Normalize.trace L r (Brauer.invariants L) (a i) (f i)


omit [IsTopologicalGroup Q] in
include L r c f in
theorem local_identity (hχ : ∀ i, χ.comp (l i) = (ε).comp (D (a i)).subtype)
    {T B : Selmer.Action ℤ Q} {j : ℕ} (e : FiniteDual T B χ j) :
    Nat.card (Tuple₁ l hl T) = Nat.card (Tuple₂ l hl T) * Nat.card (Tuple₂ l hl B) := by
  unfold Tuple₁ Tuple₂
  rw [Nat.card_pi,Nat.card_pi,Nat.card_pi,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  haveI : Finite (atLocal l hl T i).M := e.finiteT
  let u := localDual (swapDual e) (l i) (hl i) _ (hχ i)
  obtain ⟨t,ht,_,_⟩ := Brauer.local_perfect L r c (a i) (f i)
    (atLocal l hl B i) (atLocal l hl T i) j u
  have h : Nat.card (atLocal l hl B i).H2 = Nat.card (atLocal l hl T i).H0 :=
    (Nat.card_congr (Equiv.ofBijective t ht)).trans (char_card _)
  rw [(Brauer.local_euler L c (a i) j (atLocal l hl T i) e.finiteT e.torsionT).balance,h]

#print axioms local_identity

end GlobalProof.FF.EulerGrowth
end
