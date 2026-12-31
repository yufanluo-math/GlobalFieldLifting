module

public import NativeProcyclicSection
public import GroundTheory.LocalFields.AbstractLocalReciprocity.Frobenius

@[expose] public section


/-! The unramified profinite integer has a continuous power homomorphism
through every specified element of every profinite target. -/
noncomputable section
namespace LiftingAudit
open GroundTheory.ProfCoh GroundTheory.LocalField.Abstract
open GroundTheory.LocalField.Abstract.ProfiniteInteger
open scoped GroundTheory.LocalField.Abstract
set_option Elab.async false
set_option maxHeartbeats 1000000
local notation "B" => Multiplicative ℤ̂
local notation "b" => Multiplicative.ofAdd (1 : ℤ̂)

theorem markedToral_unramifiedGenerator433 : IsZHatGenerator b := by
  constructor
  · intro x
    have he : (Subgroup.zpowers b : Set B) = Set.range (fun n : ℤ => Multiplicative.ofAdd (n : ℤ̂)) := by
      ext y
      change (∃ n : ℤ, b^n=y) ↔ ∃ n : ℤ, Multiplicative.ofAdd (n : ℤ̂)=y
      simp only [← ofAdd_zsmul, zsmul_eq_mul, mul_one]
    rw [he]
    exact denseRange_intCast x.toAdd
  · intro n hn
    let N : ℕ+ := ⟨n,hn⟩
    let f : B →* Multiplicative (ZMod n) := (proj N).toAddMonoidHom.toMultiplicative
    refine ⟨f,?_,map_one (proj N)⟩
    exact (isOpen_discrete ({0} : Set (ZMod n))).preimage (continuous_proj N)

theorem markedToral_unramifiedPowers433 {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H] (X : H) :
    ∃ f : B →* H, Continuous f ∧ f b=X := by
  obtain ⟨s,cs,hs,_⟩ := NativeProcyclicSection.exists_section (MonoidHom.fst B H) continuous_fst b
    markedToral_unramifiedGenerator433 (b,X) rfl
  exact ⟨(MonoidHom.snd B H).comp s,continuous_snd.comp cs,congrArg Prod.snd hs⟩

#print axioms markedToral_unramifiedGenerator433
#print axioms markedToral_unramifiedPowers433
end LiftingAudit
