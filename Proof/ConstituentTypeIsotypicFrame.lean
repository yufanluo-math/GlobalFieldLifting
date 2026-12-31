module

public import SimpleTypeQuotientGrouping

@[expose] public section


noncomputable section
set_option maxHeartbeats 3700000

namespace LiftingCharZero.CHT

open scoped DirectSum

variable {R A V : Type*} [Ring R] [AddCommGroup V] [Module R V] [Fintype A]
variable (M : A → Submodule R V)

local notation "cl" => fun a : A => @Quotient.mk _ (constituentTypeSetoid M) a

/-- The isotypic summand of a given original constituent has coordinates
consisting of one genuine module copy per independent original summand
of that type. This is an equivariant frame over the acting ring. -/
theorem constituentTypeSummand_isotypic_frame (hi : iSupIndep M) (a : A) :
    Nonempty (constituentTypeSummand M (cl a) ≃ₗ[R]
      ({i : A // cl i = cl a} → M a)) := by
  classical
  let s : Set A := {i | cl i = cl a}
  let L := constituentTypeSummand M (cl a)
  let N (i : s) := (M i.val).comap L.subtype
  have hL : ∀ i : s, M i.val ≤ L := fun i =>
    le_iSup₂ (f := fun l (_ : cl l = cl a) => M l) i.val i.property
  have hN : DirectSum.IsInternal N := by
    change DirectSum.IsInternal (fun i : s => (M i.val).comap (⨆ l ∈ s, M l).subtype)
    apply DirectSum.isInternal_biSup_submodule_of_iSupIndep
    exact hi.comp Subtype.val_injective
  let e (i : s) : N i ≃ₗ[R] M i.val :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, hL i x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e' (i : s) : M i.val ≃ₗ[R] M a :=
    Classical.choice (show Nonempty (M i.val ≃ₗ[R] M a) from Quotient.exact i.property)
  let f := LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hN
  exact ⟨f.symm.trans ((DirectSum.linearEquivFunOnFintype R s (fun i => ↥(N i))).trans
    (LinearEquiv.piCongrRight fun i => (e i).trans (e' i)))⟩

#print axioms constituentTypeSummand_isotypic_frame

end LiftingCharZero.CHT
