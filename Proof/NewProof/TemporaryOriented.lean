module

public import NewProof.TemporaryClassField
public import NewProof.LocalNormalizedOrientation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# One normalized orientation for all arithmetic heights
-/
noncomputable section
namespace NewProof.Temporary
open Local
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p : ℕ} [Fact p.Prime]

theorem oriented (H : ClassFieldLaws K Ω p) :
    ∃ (M : Orientation K) (D : M.Presentations p),
      (∀ v h j, (D v h j).W.Normal) ∧ NumberLaws M Ω p := by
  obtain ⟨ζ,hζ,hc⟩ := compatible_primitive K p
  obtain ⟨M,D,hw,hn⟩ := normalized_orientation p ζ hζ hc
  exact ⟨M,D,hw,H.numberLaws hζ hn⟩

#print axioms oriented
end NewProof.Temporary
end
