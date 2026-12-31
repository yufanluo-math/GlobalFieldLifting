module

public import NewProof.MixedMovement

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Factoring the small quotient through the actual joint image.
No extension of a cyclotomic exponent character to the entire group
of coefficient units is needed. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix Finset
variable {G P B R ι : Type} [Group G] 
    [CommRing R] [Fintype ι] [DecidableEq ι] 
    {X : Sites G P B} {I : Ideal R} {S S' : Finset P} {b : B}
    {a h m n p s : ℕ} {z : Rˣ} {mark : ι → B} {δ : G →* Rˣ}
    {A : G →* GL ι (trunc I m)} {C : G →* GL ι (trunc I n)}

variable {D V U : Type} [Group D] [Group U] [Group V]
    {w : ℕ} {ε : G →* V} {η : G →* U} {δ₀ : G →* D}

theorem width_factor (hw : w ≤ m) (A : G →* GL ι (trunc I m)) (δ₀ : G →* D)
    (hε : ε.ker ≤ η.ker) :
    ∃ f : (A.prod (δ₀.prod ε)).range →* (widthReading hw A η).range,
      f.comp (A.prod (δ₀.prod ε)).rangeRestrict = widthMap hw A η := by
  let d := A.prod (δ₀.prod ε)
  have incl : d.rangeRestrict.ker ≤ (widthMap hw A η).ker := by
    intro g hg
    have e : d g = 1 := congrArg Subtype.val (show d.rangeRestrict g = 1 from hg)
    have ea : A g = 1 := congrArg Prod.fst e
    have ee : ε g = 1 := congrArg (fun z => z.2.2) e
    rw [width_kernel]
    exact ⟨show A g ∈ principal _ _ by rw [ea]; exact Subgroup.one_mem _,hε ee⟩
  obtain ⟨s,hs⟩ := d.rangeRestrict_surjective.hasRightInverse
  exact ⟨_,d.rangeRestrict.liftOfRightInverse_comp s hs ⟨widthMap hw A η,incl⟩⟩

theorem width_char (hw : w ≤ m) (A : G →* GL ι (trunc I m)) (η : G →* U)
    (ν : U →* (ZMod p)ˣ) :
    ∃ χ : (widthReading hw A η).range →* (ZMod p)ˣ,
      χ.comp (widthMap hw A η) = ν.comp η :=
  ⟨ν.comp ((MonoidHom.snd _ _).comp (widthReading hw A η).range.subtype),rfl⟩

theorem triple_char (hw : w ≤ m) (A : G →* GL ι (trunc I m)) (δ₀ : G →* D)
    (hε : ε.ker ≤ η.ker) (ν : U →* (ZMod p)ˣ) :
    ∃ χ : (A.prod (δ₀.prod ε)).range →* (ZMod p)ˣ,
      χ.comp (A.prod (δ₀.prod ε)).rangeRestrict = ν.comp η := by
  obtain ⟨f,hf⟩ := width_factor hw A δ₀ hε
  obtain ⟨χ,hχ⟩ := width_char hw A η ν
  exact ⟨χ.comp f,by rw [MonoidHom.comp_assoc,hf,hχ]⟩

#print axioms width_factor
#print axioms width_char
end NewProof.Mixed
end
