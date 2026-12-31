module

public import NewProof.SelmerFrameRead

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Transport of the zero-parameter tame calculation

The input is the literal matrix description in the basis of the tame
family. The output concerns its integral lattice after conjugation,
in the exact coordinates of the two cohomology evaluations.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit NewProof.Local.Frame

variable {R G n : Type} [CommRing R] [Fintype n] [DecidableEq n] [Group G]
  {π : R} {j : ℕ} {i c : n}

/-- Matrix statement at parameter zero in the basis of the tame family. -/
def TameLocal (π : R) (j : ℕ) (i c : n) (Z : Submodule R (Local.Cochain G n R))
    (φ τ : G) : Prop :=
  ∀ X Y : Matrix n n (Coeff π j), (∃ z ∈ Z, Local.modCochain π j z φ = X ∧
    Local.modCochain π j z τ = Y) ↔ X.trace = 0 ∧ diagonalTest i c X = 0 ∧
      ∃ u : Coeff π j, Y = u • single i c 1

/-- Matrix statement in a general frame. -/
def TameInFrame (π : R) (j : ℕ) (i c : n) (g : SpecialLinearGroup n R)
    (Z : Submodule R (Local.Cochain G n R)) (φ τ : G) : Prop :=
  ∀ X Y : Matrix n n (Coeff π j), (∃ z ∈ Z, Local.modCochain π j z φ = frameAction π j g X ∧
    Local.modCochain π j z τ = frameAction π j g Y) ↔ X.trace = 0 ∧ diagonalTest i c X = 0 ∧
      ∃ u : Coeff π j, Y = u • single i c 1

omit [Group G] in
theorem TameLocal.change {Z : Submodule R (Local.Cochain G n R)} {φ τ : G}
    (h : TameLocal π j i c Z φ τ) (g : SpecialLinearGroup n R) :
    TameInFrame π j i c g (Z.map (cochains (SpecialLinearGroup.toGL g)).toLinearMap) φ τ := by
  intro X Y
  rw [← h X Y]
  have eq (z : Local.Cochain G n R) (x : G) : Local.modCochain π j
      (cochains (SpecialLinearGroup.toGL g) z) x = frameAction π j g (Local.modCochain π j z x) :=
    act_map (SpecialLinearGroup.toGL g) (principalAdicMk π j) (z x)
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,hx,hy⟩
    exact ⟨z,hz,(frameAction π j g).injective ((eq z φ).symm.trans hx),
      (frameAction π j g).injective ((eq z τ).symm.trans hy)⟩
  · rintro ⟨z,hz,rfl,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,eq z φ,eq z τ⟩

theorem TameLocal.conjugate [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G]
    {σ : G →* GL n R} {w d t : ℕ} (F : Local.Family π w d t σ) {φ τ : G}
    (h : TameLocal π j i c F.lattice.Z φ τ) (g : SpecialLinearGroup n R) :
    TameInFrame π j i c g (F.conjugate (SpecialLinearGroup.toGL g)).lattice.Z φ τ :=
  h.change g

omit [Group G] in
theorem TameInFrame.criterion {Z : Submodule R (Local.Cochain G n R)} {φ τ : G}
    {g : SpecialLinearGroup n R} (h : TameInFrame π j i c g Z φ τ)
    (hic : i ≠ c) (x y : TLayer n R π j) :
    (∃ z ∈ Z, Local.modCochain π j z φ = (matrixEquiv π j i x).val ∧
      Local.modCochain π j z τ = (matrixEquiv π j i y).val) ↔
      (x,y) ∈ atTame (alpha π j i c g) (rootLine π j hic g) := by
  obtain ⟨X,hx⟩ := (frameAction π j g).surjective (matrixEquiv π j i x).val
  obtain ⟨Y,hy⟩ := (frameAction π j g).surjective (matrixEquiv π j i y).val
  rw [frame_criterion hic g x y X Y hx.symm hy.symm,← h X Y,hx,hy]

#print axioms TameLocal.conjugate
#print axioms TameInFrame.criterion
end NewProof.Selmer
