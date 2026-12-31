module

public import Unconditional.GlobalBrauerKernel
public import Unconditional.GlobalScalarLocal
public import Unconditional.GlobalInflation
public import GlobalProof.NormalizeSequence
public import NewProof.SelmerLaws
public import NewProof.SelmerEulerSequence

@[expose] public section


/-!
# The scalar kernel of localization

The geometric splitting and constant norm statements enter only through
the implication that a class vanishing locally is killed by inflation.
All cardinality inequalities are proved independently of these two facts.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof NewProof.Selmer NewProof.Selmer.Standard
open GroundTheory.FunctionField
set_option maxHeartbeats 2100000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 165000
set_option Elab.async false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (c : Cross K p)
    {ζ : K} (hz : IsPrimitiveRoot ζ p)
    (k : Type) [Field k] [Finite k] [Algebra k K] [IsFunctionField k K]
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
    (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
    (geo : Brauer.GeoSplit k K) (hs : Brauer.Hasse k K)
    {R : Type} [CommRing R] {S : Finset (FinPrime K)}
    (f : FinPrime K → Gal(AlgebraicClosure K/K))
    (A : Action R ((places K).group S)) (tr : ∀ g m, A.act g m = m)
    (e : A.M ≃+ ZMod p)
local notation "Y" => GlobalProof.FF.places K
local notation "L" => place (Y) S f
local notation "hL" => NewProof.Selmer.Standard.continuous (Y) S f
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

include c hz k k₀ full geo hs tr e

theorem local_implies_inflation (x : A.H2) (hx : loc₂ L hL A x = 0) :
    A.res2 ((Y).proj S) ((Y).quotient S).continuous x = 0 := by
  obtain ⟨z,rfl⟩ := A.d1.range.mkQ_surjective x
  obtain ⟨r⟩ := Normalize.rootSequence c
  let M : Frame K := Classical.choice (frame_exists k₀)
  let e' : A.M ≃+ ZMod (p^1) := by rw [pow_one]; exact e
  have ht : ∀ g, (digits 1 ε) g = 1 := digits_one c r hz
  apply (read_boundary tr z ((Y).proj S) ((Y).quotient S).continuous e' (digits 1 ε) ht).mpr
  apply global_boundary c r k k₀ full geo hs 1 _ (read_lc z ((Y).proj S) ((Y).quotient S).continuous e')
    (read_closed tr z ((Y).proj S) e' (digits 1 ε) ht)
  exact all_local M tr z e' (digits 1 ε) ht f (fun v hv => congrFun hx ⟨v,hv⟩)

theorem scalar_bound [Finite A.H1] (ns : S.Nonempty) :
    Finite (loc₂ L hL A).ker ∧
    Nat.card (loc₂ L hL A).ker * p^S.card ≤ Nat.card A.H1 := by
  let M : Frame K := Classical.choice (frame_exists k₀)
  exact subkernel_bound M c hz k₀ ns A tr e (fun x : (loc₂ L hL A).ker => x.val)
    Subtype.val_injective
    (fun x => local_implies_inflation c hz k k₀ full geo hs f A tr e x.val x.property)

theorem scalar_bound_H0 [Finite A.H1] (ns : S.Nonempty) :
    Finite (loc₂ L hL A).ker ∧
    Nat.card (loc₂ L hL A).ker * Nat.card A.H0 * p^(S.card - 1) ≤ Nat.card A.H1 := by
  obtain ⟨fin,h⟩ := scalar_bound c hz k k₀ full geo hs f A tr e ns
  let i : A.H0 ≃ A.M := {
    toFun := Subtype.val
    invFun := fun x => ⟨x,(A.invariant_iff x).mpr (fun g => tr g x)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine ⟨fin,?_⟩
  rw [Nat.card_congr i,Nat.card_congr e.toEquiv,Nat.card_zmod,mul_assoc,
    ← pow_succ',Nat.sub_add_cancel (Finset.card_pos.mpr ns)]
  exact h

#print axioms local_implies_inflation
#print axioms scalar_bound
#print axioms scalar_bound_H0
end GlobalProof.FF.Kummer
end
