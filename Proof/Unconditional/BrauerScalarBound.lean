module

public import Unconditional.BrauerFull
public import Unconditional.BrauerHasseProof
public import Unconditional.TsenGeoSplit
public import Unconditional.GlobalScalar

@[expose] public section


/-! The scalar kernel estimate over a cross-characteristic function
field containing the p-th roots of unity. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof NewProof.Selmer NewProof.Selmer.Standard
set_option maxHeartbeats 970000
set_option maxRecDepth 9500
set_option synthInstance.maxHeartbeats 125000
set_option Elab.async false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (c : Cross K p)
    {ζ : K} (hz : IsPrimitiveRoot ζ p)
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
    {R : Type} [CommRing R] {S : Finset (FinPrime K)}
    (f : FinPrime K → Gal(AlgebraicClosure K/K))
    (A : Action R ((places K).group S)) (tr : ∀ g m, A.act g m = m)
    (e : A.M ≃+ ZMod p)
local notation "Y" => GlobalProof.FF.places K
local notation "L" => place (Y) S f
local notation "hL" => NewProof.Selmer.Standard.continuous (Y) S f
include c hz k₀ tr e

theorem scalar_bound [Finite A.H1] (ns : S.Nonempty) :
    Finite (loc₂ L hL A).ker ∧
    Nat.card (loc₂ L hL A).ker * p^S.card ≤ Nat.card A.H1 := by
  apply with_constants k₀ K
  intro k _ _ _ _ hf
  exact Kummer.scalar_bound c hz k k₀ (full_constants hf) (Tsen.geoSplit k K)
    (hasse k k₀ (full_constants hf)) f A tr e ns

theorem scalar_bound_H0 [Finite A.H1] (ns : S.Nonempty) :
    Finite (loc₂ L hL A).ker ∧
    Nat.card (loc₂ L hL A).ker * Nat.card A.H0 * p^(S.card - 1) ≤ Nat.card A.H1 := by
  apply with_constants k₀ K
  intro k _ _ _ _ hf
  exact Kummer.scalar_bound_H0 c hz k k₀ (full_constants hf) (Tsen.geoSplit k K)
    (hasse k k₀ (full_constants hf)) f A tr e ns

#print axioms scalar_bound
#print axioms scalar_bound_H0
end GlobalProof.FF.Brauer
end
