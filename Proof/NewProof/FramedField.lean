module

public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# One finite field containing all local embeddings and a prescribed extension
-/
noncomputable section
namespace NewProof.Framed
open IntermediateField

theorem common_field (K F V : Type) [Field K] [Field F] [Field V]
    [Algebra K F] [Algebra K V] [Module.Finite K F] [Module.Finite K V]
    [Algebra.IsSeparable K F] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Module.Finite K E),
      Nat.card (F →ₐ[K] E) = Module.finrank K F ∧ Nonempty (V →ₐ[K] E) := by
  let Ω := AlgebraicClosure K
  let i : V →ₐ[K] Ω := IsAlgClosed.lift
  let E := normalClosure K F Ω ⊔ i.fieldRange
  let : Module.Finite K i.fieldRange := i.toLinearMap.finiteDimensional_range
  let : Module.Finite K E := (normalClosure K F Ω).finiteDimensional_sup i.fieldRange
  have hi : i.fieldRange ≤ E := le_sup_right
  have hf (f : F →ₐ[K] Ω) : f.fieldRange ≤ E :=
    f.fieldRange_le_normalClosure.trans le_sup_left
  let e : (F →ₐ[K] E) ≃ (F →ₐ[K] Ω) := {
    toFun := fun f => E.val.comp f
    invFun := fun f => f.codRestrict E.toSubalgebra (fun x => hf f ⟨x,rfl⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  refine ⟨E,inferInstance,inferInstance,inferInstance,?_,
    ⟨i.codRestrict E.toSubalgebra (fun x => hi ⟨x,rfl⟩)⟩⟩
  rw [Nat.card_congr e]
  exact AlgHom.natCard_of_splits K F Ω (fun _ => IsAlgClosed.splits _)

#print axioms common_field
end NewProof.Framed
