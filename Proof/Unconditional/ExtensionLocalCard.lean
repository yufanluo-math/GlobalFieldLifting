module

public import Unconditional.ExtensionCounter
public import Unconditional.ExtensionLabels
public import Unconditional.BrauerTatePerfect
public import Unconditional.GlobalDual

@[expose] public section


/-!
# Local order of the permutation module

Local Tate duality in bidegree (2,0) identifies the order of the
second cohomology with that of the invariant Cartier dual. The latter
is estimated simultaneously at all the primes by their orbit labels.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open NewProof NewProof.Selmer NewProof.Selmer.Standard GlobalProof.FF.Shapiro GlobalProof.FF.GlobalLong
set_option maxHeartbeats 1650000
set_option maxRecDepth 14500
set_option synthInstance.maxHeartbeats 175000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

section character
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) (c : Cross K p)
local notation "χ₀" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

include L r c in
theorem local_card (a : Point K) (A B : Selmer.Action ℤ (D a))
    (e : FiniteDual A B ((χ₀).comp (D a).subtype) 1) : Nat.card A.H2 = Nat.card B.H0 := by
  obtain ⟨t,h,_,_⟩ := Brauer.local_perfect L r c a 1 A B 1 e
  haveI := e.finiteD
  exact (Nat.card_congr (Equiv.ofBijective _ h)).trans (char_card B.H0)
end character

section permutation
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] (W : Cosets G H) (p : ℕ) [Fact p.Prime]
local notation "P" => Shapiro.Cosets.ind W (Shapiro.trivial H p)

theorem finite_perm : Finite (P).M := by
  haveI : Finite (Shapiro.trivial H p).M := inferInstanceAs (Finite (ZMod p))
  exact W.ind_fin _

omit [Fact p.Prime] in
theorem kill_perm : ∀ x : (P).M, p^1 • x = 0 := by
  rw [pow_one]
  exact W.ind_kill _ _ (trivial_kill H p)
end permutation

variable {K F : Type} [Field K] [Field F] {p : ℕ} [Fact p.Prime]
    (L : ∀ a : Point K, LocalModel a)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p) (c : Cross K p)
    {S : Finset (FinPrime K)} {J : Subgroup ((places K).group S)} {V : Type} [Fintype V]
    (M : Model F K p J) (cmp : Compatible M)
    (W : Cosets ((places K).group S) ((places M.E).group M.T))
    (hi : ∀ h, W.i h = (M.e h).val)
    {a : V → Point K} {l : ∀ i, D (a i) →* (places K).group S}
    (hl : ∀ i, Continuous (l i)) (b : Alignment a l)
local notation "χ₀" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p
local notation "Z" => GlobalProof.FF.places M.E
local notation "P" => Shapiro.Cosets.ind W (Shapiro.trivial _ p)

include L r c cmp hi b in
theorem tuple_bound : Nat.card (Tuple₂ l hl (P)) ≤ p ^ M.T.card := by
  let χ i := (χ₀).comp (D (a i)).subtype
  have hc (i) : Continuous (χ i) :=
    (cyclotomicCharacter.continuous p K (AlgebraicClosure K)).comp continuous_subtype_val
  let B (i) := dual (atLocal l hl (P) i) (kill_perm W p) (finite_perm W p) (hc i)
  let e (i) : FiniteDual (atLocal l hl (P) i) (B i) (χ i) 1 :=
    dualPair (atLocal l hl (P) i) (kill_perm W p) (finite_perm W p) (hc i)
  obtain ⟨mark,orbit⟩ := coordinate_labels M cmp W hi b
  have hb := weight_bound (p := p) (ε := χ) (B := B) W l hl e mark orbit
  rw [Nat.card_eq_fintype_card (α := ↥M.T),Fintype.card_coe] at hb
  refine le_trans (le_of_eq ?_) hb
  unfold Tuple₂
  rw [Nat.card_pi,Nat.card_pi]
  exact Finset.prod_congr rfl (fun i _ => local_card L r c (a i) _ _ (e i))

#print axioms tuple_bound
end GlobalProof.FF.Extension
end
