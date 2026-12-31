module

public import ConstituentMultiplicityAction
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section


noncomputable section

namespace LiftingCharZero.CHT

variable {k G J W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- Coordinates of the actual finite left cosets. The fiber identity
says that q records the left cosets of H, and representatives pick
a given integral induction frame. -/
structure InductionCosetFrame (H : Subgroup G) (J : Type*) where
  coset : G → J
  representatives : J → G
  section_law : ∀ j, coset (representatives j) = j
  perm : G →* Equiv.Perm J
  equivariance : ∀ g x, coset (g*x) = perm g (coset x)
  fiber : ∀ x y, coset x = coset y ↔ x⁻¹*y ∈ H

/-- The frame of the literal left cosets for an arbitrary subgroup. -/
def actualInductionCosetFrame (H : Subgroup G) :
    InductionCosetFrame H (G ⧸ H) where
  coset := QuotientGroup.mk
  representatives := Quotient.out
  section_law := QuotientGroup.out_eq'
  perm := MulAction.toPermHom G (G ⧸ H)
  equivariance _ _ := rfl
  fiber _ _ := QuotientGroup.eq

variable {H : Subgroup G} (frame : InductionCosetFrame H J)

/-- The actual stabilizer element giving the corresponding block
of the induced representation. -/
def inductionCosetBlock (g : G) (j : J) : H :=
  ⟨(frame.representatives (frame.perm g j))⁻¹ * (g * frame.representatives j), by
    apply (frame.fiber _ _).mp
    rw [frame.section_law, frame.equivariance, frame.section_law]⟩

theorem inductionCosetBlock_one (j : J) : inductionCosetBlock frame 1 j = 1 := by
  apply Subtype.ext
  change (frame.representatives (frame.perm 1 j))⁻¹ * (1 * frame.representatives j) = 1
  rw [map_one]
  change (frame.representatives j)⁻¹ * (1 * frame.representatives j) = 1
  rw [one_mul, inv_mul_cancel]

theorem inductionCosetBlock_mul (g h : G) (j : J) :
    inductionCosetBlock frame (g*h) j =
      inductionCosetBlock frame g (frame.perm h j) * inductionCosetBlock frame h j := by
  apply Subtype.ext
  change (frame.representatives (frame.perm (g*h) j))⁻¹ * ((g*h)*frame.representatives j) =
    ((frame.representatives (frame.perm g (frame.perm h j)))⁻¹*(g*frame.representatives (frame.perm h j))) *
      ((frame.representatives (frame.perm h j))⁻¹*(h*frame.representatives j))
  rw [map_mul]
  change (frame.representatives (frame.perm g (frame.perm h j)))⁻¹ * ((g*h)*frame.representatives j) = _
  group

/-- The induced linear representation in the given finite coset frame.
Multiplicativity follows from the actual stabilizer block identity. -/
def induceInCosetFrame (ρ : H →* (W ≃ₗ[k] W)) : G →* Module.End k (J → W) where
  toFun g :=
    { toFun x j := ρ (inductionCosetBlock frame g ((frame.perm g)⁻¹ j))
        (x ((frame.perm g)⁻¹ j))
      map_add' x y := by funext j; exact (ρ _).map_add _ _
      map_smul' a x := by funext j; exact (ρ _).map_smul _ _ }
  map_one' := by
    apply LinearMap.ext
    intro x
    funext j
    change ρ (inductionCosetBlock frame 1 ((frame.perm 1)⁻¹ j))
      (x ((frame.perm 1)⁻¹ j)) = x j
    rw [map_one, inv_one]
    change ρ (inductionCosetBlock frame 1 j) (x j) = x j
    rw [inductionCosetBlock_one, map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext j
    change ρ (inductionCosetBlock frame (g*h) ((frame.perm (g*h))⁻¹ j))
      (x ((frame.perm (g*h))⁻¹ j)) =
      ρ (inductionCosetBlock frame g ((frame.perm g)⁻¹ j))
        (ρ (inductionCosetBlock frame h ((frame.perm h)⁻¹ ((frame.perm g)⁻¹ j)))
          (x ((frame.perm h)⁻¹ ((frame.perm g)⁻¹ j))))
    rw [map_mul, mul_inv_rev]
    change ρ (inductionCosetBlock frame (g*h) ((frame.perm h)⁻¹ ((frame.perm g)⁻¹ j)))
      (x ((frame.perm h)⁻¹ ((frame.perm g)⁻¹ j))) = _
    rw [inductionCosetBlock_mul, show frame.perm h ((frame.perm h)⁻¹ ((frame.perm g)⁻¹ j)) =
      (frame.perm g)⁻¹ j from (frame.perm h).apply_symm_apply _, map_mul]
    rfl

theorem induceInCosetFrame_apply_at_column (ρ : H →* (W ≃ₗ[k] W)) (g : G) (j : J) (x : J → W) :
    induceInCosetFrame frame ρ g x (frame.perm g j) = ρ (inductionCosetBlock frame g j) (x j) := by
  change ρ (inductionCosetBlock frame g ((frame.perm g).symm (frame.perm g j)))
    (x ((frame.perm g).symm (frame.perm g j))) = _
  rw [(frame.perm g).symm_apply_apply]

variable {W' : Type*} [AddCommGroup W'] [Module k W']

/-- An intertwiner of stabilizer representations induces an
intertwiner on the original group in the literal coset frame. -/
theorem induceInCosetFrame_intertwining
    (ρ : H →* (W ≃ₗ[k] W)) (ρ' : H →* (W' ≃ₗ[k] W'))
    (f : W →ₗ[k] W')
    (hf : ∀ h w, f (ρ h w) = ρ' h (f w))
    (g : G) (x : J → W) (j : J) :
    f (induceInCosetFrame frame ρ g x j) =
      induceInCosetFrame frame ρ' g (f ∘ x) j := hf _ _

#print axioms actualInductionCosetFrame
#print axioms inductionCosetBlock_mul
#print axioms induceInCosetFrame_apply_at_column
#print axioms induceInCosetFrame_intertwining

end LiftingCharZero.CHT
