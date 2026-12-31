module

public import NewProof.SelmerEulerCharacter

@[expose] public section


/-! Count characters vanishing on the image of global restriction.
Evaluation on a single local component detects every dual invariant. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Selmer NewProof.Selmer.Standard
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

theorem annihilator_bound {V B : Type} [Fintype V] [AddCommGroup B]
    {A : V → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)]
    (i₀ : V) (t : ∀ i, A i →+ B →+ RationalCircle)
    (inj : Function.Injective (t i₀).flip)
    (N : AddSubgroup (∀ i, A i)) (hn : ∀ x ∈ N, ∀ y, ∑ i, t i (x i) y = 0) :
    Nat.card N * Nat.card B ≤ Nat.card (∀ i, A i) := by
  classical
  let u (y : B) : (∀ i, A i) →+ RationalCircle :=
    AddMonoidHom.mk' (fun x => ∑ i, t i (x i) y) (by
      intro a b
      simp only [Pi.add_apply,map_add,AddMonoidHom.add_apply,Finset.sum_add_distrib])
  let q := QuotientAddGroup.mk' N
  let f : B → Char ((∀ i, A i) ⧸ N) := fun y =>
    QuotientAddGroup.lift N (u y) (fun x hx => hn x hx y)
  have eval (y : B) (x : A i₀) : f y (q (Pi.single i₀ x)) = t i₀ x y := by
    change ∑ i, t i (Pi.single i₀ x i) y = _
    rw [Finset.sum_eq_single i₀]
    · rw [Pi.single_eq_same]
    · intro i _ ne
      rw [Pi.single_eq_of_ne ne,map_zero]; rfl
    · simp
  have inject : Function.Injective f := by
    intro y z eq
    apply inj
    apply AddMonoidHom.ext
    intro x
    exact (eval y x).symm.trans ((DFunLike.congr_fun eq _).trans (eval z x))
  have := char_finite ((∀ i, A i) ⧸ N)
  have h := Nat.card_le_card_of_injective f inject
  rw [char_card] at h
  rw [N.card_eq_card_quotient_mul_card_addSubgroup,mul_comm (Nat.card N)]
  exact Nat.mul_le_mul_right _ h

#print axioms annihilator_bound
end GlobalProof.FF.Brauer
end
