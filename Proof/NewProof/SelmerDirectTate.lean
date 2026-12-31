module

public import NewProof.SelmerCup
public import NewProof.SelmerRootPair

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Local Tate duality on the framed root at the selected prime. -/
noncomputable section
namespace NewProof.Selmer
open IsLocalRing

variable {R H A E : Type} [CommRing R] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [AddCommGroup A] [Module R A] {I : Subgroup H} {p q k : ℕ}
  [IsDomain R] [IsDiscreteValuationRing R] [CharP (ResidueField R) p] {π : R}
  {T D : Action R H} [Finite T.M] [Finite D.M]
  {i : A →ₗ[R] T.M} {β : D.M →ₗ[R] A}
  {ev : T.M → D.M → E} {inv : (H → H → E) → RationalCircle}
  {P : Pairing R T.H1 D.H1 RationalCircle}

def Presentation.local_duality (B : Presentation I p q) (hp : p.Prime) (hπ : Irreducible π)
    (norm : π^k ∣ (q : R)-1) (U : SplitPair i β) (cup : CupFormula ev inv P)
    (adj : ∀ x y, ev (U.primal x) y = ev x (U.dual y))
    (ht : ∀ g x, T.act g x = x) (hd : ∀ g y, D.act g y = y)
    (tk : ∀ x : T.M, π^k • x = 0) (dk : ∀ x : D.M, π^k • x = 0)
    (inj : Function.Injective P.pair.flip) (unram : UnramifiedCup I P) :
    LocalDuality P (T.tameRead ht B.φ B.τ) (D.tameRead hd B.φ B.τ) i β :=
  U.ofCup cup adj ht hd B hp (killed_by_residue_power hπ tk) (killed_by_residue_power hπ dk)
    (T.at_tame ht B.φ B.τ hp hπ B.prime B.tame tk norm)
    (D.at_tame hd B.φ B.τ hp hπ B.prime B.tame dk norm) inj unram

#print axioms Presentation.local_duality
end NewProof.Selmer
