module

public import FiniteSelmerExactCount

@[expose] public section


/-! For endomorphisms of a finite abelian group, exactness at one term
of a two-periodic complex gives exactness at the other term. -/
namespace GlobalProof.FF.Kummer
open LiftingAudit.FiniteSelmerExactCount
set_option Elab.async false

theorem norm_ker {A : Type} [AddCommGroup A] [Finite A] (N d : A →+ A)
    (a : ∀ x, N (d x) = 0) (b : ∀ x, d x = 0 → ∃ y, N y = x) :
    ∀ x, N x = 0 → ∃ y, d y = x := by
  have l : d.range ≤ N.ker := by
    rintro _ ⟨y,rfl⟩
    exact a y
  have r : d.ker ≤ N.range := fun x hx => b x hx
  let i : d.range → N.ker := fun x => ⟨x.val,l x.property⟩
  let j : d.ker → N.range := fun x => ⟨x.val,r x.property⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun x : N.ker => x.val) h)
  have hj : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun x : N.range => x.val) h)
  have card : Nat.card d.range = Nat.card N.ker := by
    apply Nat.le_antisymm (Nat.card_le_card_of_injective i hi)
    apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := d.ker))
    calc
      Nat.card N.ker * Nat.card d.ker ≤ Nat.card N.ker * Nat.card N.range :=
        Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective j hj)
      _ = Nat.card A := (card_map N).symm
      _ = Nat.card d.range * Nat.card d.ker := (card_map d).trans (mul_comm _ _)
  letI := Fintype.ofFinite d.range
  letI := Fintype.ofFinite N.ker
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at card
  let e := Fintype.equivOfCardEq card
  have onto : Function.Surjective (i ∘ e.symm) :=
    Finite.injective_iff_surjective.mp (hi.comp e.symm.injective)
  intro x hx
  obtain ⟨z,hz⟩ := onto ⟨x,hx⟩
  have he : (e.symm z).val = x := congrArg Subtype.val hz
  exact he ▸ (e.symm z).property

#print axioms norm_ker
end GlobalProof.FF.Kummer
