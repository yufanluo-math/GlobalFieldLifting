module

public import Unconditional.BrauerRule
public import GlobalProof.Normalize

@[expose] public section


/-! Local invariants for all chosen comparisons with the completions.
These are the first three components of Lim.Arithmetic.data. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GlobalProof.FF.Normalize GroundTheory.ProfCoh NewProof.Selmer
open CategoryTheory
set_option maxRecDepth 11000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] (L : ∀ a : Point K, LocalModel a)

def invariants : Normalize.Invariants L := fun a => inv (L a).F (L a).E

theorem inj : ∀ a, Function.Injective (invariants L a) :=
  fun a => inv_injective (L a).F (L a).E

theorem rule (p : ℕ) [Fact p.Prime] :
    ∀ a, ∀ j : ℕ, 0 < j → UnramifiedRule (invariants L a) (p^j) :=
  fun a j _ => unramifiedRule (L a).F (L a).E (p^j)

theorem data (p : ℕ) [Fact p.Prime] :
    ∃ β : Normalize.Invariants L, (∀ a, Function.Injective (β a)) ∧
      (∀ a, ∀ j : ℕ, 0 < j → UnramifiedRule (β a) (p^j)) :=
  ⟨invariants L,inj L,rule L p⟩

#print axioms inj
#print axioms rule
#print axioms data
end GlobalProof.FF.Brauer
end
