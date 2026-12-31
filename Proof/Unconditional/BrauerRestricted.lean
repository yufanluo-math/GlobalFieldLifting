module

public import Unconditional.BrauerProduct
public import Unconditional.BrauerEulerPoint
public import NewProof.SelmerEulerSequence

@[expose] public section


/-! Restriction of a global coefficient pairing to arbitrary local
homomorphisms, and the sum of the local pairings on the full product. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Selmer NewProof.Selmer.Standard
attribute [local instance 2500] Submodule.module
set_option Elab.async false
set_option maxRecDepth 9400
set_option maxHeartbeats 810000
set_option synthInstance.maxHeartbeats 105000

variable {K : Type} [Field K] {p j : ℕ} [Fact p.Prime]
    (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) (c : Cross K p)
    {Q : Type} [Group Q] [TopologicalSpace Q]
    {T B : NewProof.Selmer.Action ℤ Q} {χ : Q →* ℤ_[p]ˣ}
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
include c

theorem restricted_at (a : Point K) (f : Γ) (l : D a →* Q) (hl : Continuous l)
    (hχ : χ.comp l = (ε).comp (D a).subtype) (e : FiniteDual T B χ j) :
    ∃ t : (T.restrict l hl).H2 →+ (B.restrict l hl).H0 →+ RationalCircle,
      Function.Bijective t ∧ Function.Bijective t.flip ∧
      ∀ (x : (T.restrict l hl).Z2) (y : (B.restrict l hl).H0),
        t ((T.restrict l hl).d1.range.mkQ x) y =
          Normalize.trace L r (invariants L) a f (fun g h => e.e.pair (x.val g h) y.val) :=
  local_perfect L r c a f _ _ j (localDual e l hl _ hχ)

abbrev FullPair {V : Type} (A B : V → Type) [∀ i, AddCommGroup (A i)]
    [∀ i, AddCommGroup (B i)] := (∀ i, A i) →+ (∀ i, B i) →+ RationalCircle

theorem restricted_perfect {V : Type} [Fintype V] (a : V → Point K) (f : V → Γ)
    (l : ∀ i, D (a i) →* Q) (hl : ∀ i, Continuous (l i))
    (hχ : ∀ i, χ.comp (l i) = (ε).comp (D (a i)).subtype) (e : FiniteDual T B χ j) :
    letI : ∀ i, AddCommGroup (T.restrict (l i) (hl i)).H2 := fun _ => inferInstance
    letI : ∀ i, AddCommGroup (B.restrict (l i) (hl i)).H0 := fun _ => inferInstance
    ∃ t : FullPair (fun i => (T.restrict (l i) (hl i)).H2) (fun i => (B.restrict (l i) (hl i)).H0),
      Function.Bijective t ∧ Function.Bijective t.flip ∧
      ∀ (x : ∀ i, (T.restrict (l i) (hl i)).Z2) (y : ∀ i, (B.restrict (l i) (hl i)).H0),
        t (fun i => (T.restrict (l i) (hl i)).d1.range.mkQ (x i)) y =
          ∑ i, Normalize.trace L r (invariants L) (a i) (f i)
            (fun g h => e.e.pair ((x i).val g h) (y i).val) := by
  letI : ∀ i, AddCommGroup (T.restrict (l i) (hl i)).H2 := fun _ => inferInstance
  letI : ∀ i, AddCommGroup (B.restrict (l i) (hl i)).H0 := fun _ => inferInstance
  choose t ht hs he using fun i => restricted_at L r c (a i) (f i) (l i) (hl i) (hχ i) e
  obtain ⟨h₁,h₂⟩ := product_perfect (X:=fun i => (T.restrict (l i) (hl i)).H2)
    (Y:=fun i => (B.restrict (l i) (hl i)).H0) t ht hs
  refine ⟨productPair (X:=fun i => (T.restrict (l i) (hl i)).H2)
    (Y:=fun i => (B.restrict (l i) (hl i)).H0) t,h₁,h₂,?_⟩
  intro x y
  rw [productPair_apply]
  exact Finset.sum_congr rfl (fun i _ => he i (x i) (y i))

#print axioms restricted_at
#print axioms restricted_perfect
end GlobalProof.FF.Brauer
end
