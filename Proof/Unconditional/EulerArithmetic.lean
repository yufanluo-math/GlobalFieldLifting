module

public import Unconditional.EulerInputs
public import Unconditional.EulerTate
public import Unconditional.GlobalLocal

@[expose] public section


/-!
# Cyclotomic descent and local orders for the Euler argument
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof NewProof.Selmer NewProof.Selmer.Standard GlobalProof.FF.Normalize
open GlobalProof.FF.Lim GlobalProof.FF.GlobalLong
set_option maxRecDepth 14000
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (c : Cross K p)
  (S : Finset (FinPrime K)) (L : ∀ a : Point K, LocalModel a)
  (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
local notation "Y" => GlobalProof.FF.places K
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

include c in
theorem cyclo : ∃ χ : (Y).group S →* ℤ_[p]ˣ,
    Continuous χ ∧ χ.comp ((Y).proj S) = ε := by
  have h : (Y).Supported S ε := fun v _ g hg => cyclo_inertia c (base v) g hg
  have ce : Continuous ε := cyclotomicCharacter.continuous p K (AlgebraicClosure K)
  have cl : IsClosed ((ε).ker : Set Gal(AlgebraicClosure K/K)) := isClosed_eq ce continuous_const
  exact ⟨(Y).descend S ε cl h,(Y).descend_cont S ε cl ce h,rfl⟩

include c in
theorem tate (v : FinPrime K) :
    LocalTate (localGroup v) ℤ ((ε).comp ((Y).loc v))
      (trace L r (Brauer.invariants L) (base v) 1) where
  boundaries := kills (L (base v)).comparison c r (Brauer.invariants L (base v))
  tate T B j e := Euler.localTate L r v T B j e (away c v)
    (order_local c v j e.finiteT e.torsionT)
    (isCartier r e (MonoidHom.id (localGroup v)) ((Y).loc v) c (MonoidHom.ext fun _ => rfl))

include c L in
theorem all_local (v : FinPrime K) (j : ℕ) : AllEuler (localGroup v) ℤ (p^j) := by
  intro A fin kill
  obtain ⟨h₂,he⟩ := Euler.of_model (L (base v)) A fin (order_local c v j fin kill)
  refine ⟨fin,Nat.finite_of_card_ne_zero ?_,he⟩
  rw [he]
  exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne'

#print axioms cyclo
#print axioms tate
end GlobalProof.FF.EulerGrowth
end
