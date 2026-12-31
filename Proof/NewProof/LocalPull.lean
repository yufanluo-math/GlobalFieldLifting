module

public import NewProof.LocalFamily

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Pullback through a continuous quotient preserves all invariants of a
local family, including saturation in the ambient space of cochains. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit

variable {R G H ι : Type} [CommRing R] [IsDomain R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Fintype ι] [DecidableEq ι] {π : R} {w d t : ℕ} {σ₀ : G →* GL ι R}
  (p : H →* G) (hp : Function.Surjective p) (hc : Continuous p)

namespace Lattice
variable (L : Lattice π t σ₀)

def restriction : L.Z →ₗ[R] Cochain H ι R :=
  (LinearMap.funLeft R (Matrix ι ι R) p).comp L.Z.subtype

include hp in
omit [IsDomain R] [TopologicalSpace H] in
theorem restriction_injective : Function.Injective (L.restriction p) := by
  intro z y he
  apply Subtype.ext
  funext g
  obtain ⟨h,rfl⟩ := hp g
  exact congrFun he h

include hp in
omit [TopologicalSpace H] in
theorem pull_saturated (hπ : π ≠ 0) (z : Cochain H ι R)
    (hz : π • z ∈ LinearMap.range (L.restriction p)) :
    z ∈ LinearMap.range (L.restriction p) := by
  obtain ⟨y,he⟩ := hz
  choose s hs using hp
  have hz' : π • (z ∘ s) = y.val := by
    funext g
    change (π • z) (s g) = _
    rw [← he]
    change y.val (p (s g)) = _
    rw [hs]
  have hy : z ∘ s ∈ L.Z := L.saturated _ (hz'.symm ▸ y.property)
  refine ⟨⟨_,hy⟩, ?_⟩
  apply smul_right_injective (Cochain H ι R) hπ
  dsimp only
  rw [← he]
  exact congrArg (fun f : Cochain G ι R => f ∘ p) hz'

def pull (hp : Function.Surjective p) (hc : Continuous p) (hπ : π ≠ 0) :
    Lattice π t (σ₀.comp p) :=
  let e := LinearEquiv.ofInjective (L.restriction p) (L.restriction_injective p hp)
  { Z := LinearMap.range (L.restriction p)
    finite := by
      let := L.finite
      exact Module.Finite.equiv e
    free := by
      let := L.free
      exact Module.Free.of_equiv e
    rank := e.finrank_eq.symm.trans L.rank
    continuous := by
      rintro _ ⟨z,rfl⟩
      exact (L.continuous _ z.property).comp hc
    trace := by
      rintro _ ⟨z,rfl⟩ h
      exact L.trace _ z.property (p h)
    cocycle := by
      rintro _ ⟨z,rfl⟩ g h
      change z.val (p (g * h)) = _
      rw [map_mul p]
      exact L.cocycle _ z.property (p g) (p h)
    saturated := L.pull_saturated p hp hπ
    cobound := fun B => ⟨⟨_,L.cobound B⟩,rfl⟩ }

include hp hc in
theorem pull_image (hπ : π ≠ 0) :
    ((L.pull p hp hc hπ).Z : Set (Cochain H ι R)) =
      (fun z => z ∘ p) '' (L.Z : Set (Cochain G ι R)) := by
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩

include hp hc in
theorem pull_image_mod (hπ : π ≠ 0) (r : ℕ) :
    modCochain π r '' ((L.pull p hp hc hπ).Z : Set (Cochain H ι R)) =
      (fun z => z ∘ p) '' (modCochain π r '' (L.Z : Set (Cochain G ι R))) := by
  rw [L.pull_image p hp hc hπ, Set.image_image, Set.image_image]
  rfl

end Lattice

def Family.pull (F : Family π w d t σ₀) (hp : Function.Surjective p)
    (hc : Continuous p) (hπ : π ≠ 0) : Family π w d t (σ₀.comp p) where
  deep := F.deep
  members := (fun σ => σ.comp p) '' F.members
  center := ⟨σ₀,F.center,rfl⟩
  continuous := by
    rintro _ ⟨σ,hs,rfl⟩
    exact (F.continuous σ hs).comp hc
  det := by
    rintro _ ⟨σ,hs,rfl⟩ g
    exact F.det σ hs (p g)
  congr := by
    rintro _ ⟨σ,hs,rfl⟩ g
    exact F.congr σ hs (p g)
  lattice := F.lattice.pull p hp hc hπ
  constant := by
    rintro _ ⟨σ,hs,rfl⟩
    obtain ⟨L,hL⟩ := F.constant σ hs
    refine ⟨L.pull p hp hc hπ, fun r hr => ?_⟩
    rw [L.pull_image_mod p hp hc hπ, F.lattice.pull_image_mod p hp hc hπ, hL r hr]
  correct := by
    rintro _ ⟨σ,hs,rfl⟩ a ha r hr _ ⟨z,rfl⟩
    obtain ⟨τ,ht,hcorr⟩ := F.correct σ hs a ha r hr z.val z.property
    exact ⟨_,⟨τ,ht,rfl⟩,fun g => hcorr (p g)⟩

#print axioms Family.pull

end NewProof.Local
