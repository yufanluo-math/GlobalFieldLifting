module

public import Unconditional.BrauerTatePerfect
public import Unconditional.GlobalDimension

@[expose] public section


/-! Local Euler characteristic and finiteness at any prolongation. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Euler ValuativeRel GroundTheory.ProfCoh
attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option maxRecDepth 9600
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (L : ∀ a : Point K, LocalModel a) (c : Cross K p)
include L c

theorem local_count (a : Point K) (j : ℕ) (T : NewProof.Selmer.Action ℤ (D a))
    (fin : Finite T.M) (kill : ∀ x : T.M, p^j • x = 0) :
    Finite T.H2 ∧ Nat.card T.H1 = Nat.card T.H2 * Nat.card T.H0 := by
  let M := L a
  let C := M.comparison
  let A := rep T C.e C.he
  let : Finite A := fin
  obtain ⟨hf,h⟩ := Euler.count A (residue_point M (Lim.order_local c a.v j fin kill))
  let u := Euler.one T C.e C.he C.continuous_symm
  let w := two T C.e C.he C.continuous_symm
  let t := zero T C.e C.he
  refine ⟨Finite.of_injective w w.injective,?_⟩
  rw [Nat.card_congr u.toEquiv,Nat.card_congr w.toEquiv,Nat.card_congr t.toEquiv]
  exact h

theorem local_euler (a : Point K) (j : ℕ) : GlobalLong.AllEuler (D a) ℤ (p^j) := by
  intro T fin kill
  obtain ⟨hf,he⟩ := local_count L c a j T fin kill
  refine ⟨fin,Nat.finite_of_card_ne_zero ?_,he⟩
  rw [he]
  exact (Nat.mul_pos Nat.card_pos Nat.card_pos).ne'

#print axioms local_count
#print axioms local_euler
end GlobalProof.FF.Brauer
end
