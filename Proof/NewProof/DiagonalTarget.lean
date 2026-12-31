module

public import NewProof.MixedLocal
public import NewProof.RootMatrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The integral condition at a marked diagonal prime, in the same coordinates
at all heights. This only prescribes inertia. Frobenius may vary diagonally. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix NewProof.Trunc
variable {G P B R ι : Type} [Group G] [CommRing R] [Fintype ι] [DecidableEq ι]
  {X : Sites G P B} {b : B} {I : Ideal R} {i : ι} {z : Rˣ}
  {U V : X.decomp b →* GL ι R}

def DiagonalTarget (X : Sites G P B) (b : B) (I : Ideal R) (i : ι) (z : Rˣ)
    (U : X.decomp b →* GL ι R) : Prop :=
  ∃ C ∈ principal (ι:=ι) I 1, U (localTame X b) = C * pivot i z * C⁻¹ ∧
    ∀ g : X.decomp b, ∃ a : ι → R, (C⁻¹ * U g * C).val = diagonal a

theorem DiagonalTarget.conj (hu : DiagonalTarget X b I i z U)
    {W : GL ι R} (hw : W ∈ principal I 1) (he : ∀ g, V g = W*U g*W⁻¹) :
    DiagonalTarget X b I i z V := by
  obtain ⟨C,hc,hτ,hD⟩ := hu
  refine ⟨W*C,(principal I 1).mul_mem hw hc,?_,?_⟩
  · rw [he,hτ,_root_.mul_inv_rev]
    simp only [mul_assoc]
  · intro g
    obtain ⟨d,hd⟩ := hD g
    refine ⟨d,?_⟩
    rw [he,_root_.mul_inv_rev]
    simp only [mul_assoc,inv_mul_cancel_left,← hd]

end NewProof.Mixed
end
