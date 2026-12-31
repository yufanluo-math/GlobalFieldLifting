module

public import NewProof.LocalRealize

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The pointwise form of the family condition. The input correction z
is a cochain over the residue quotient, in the lattice at the current
member. Its multiple by π^a is the canonical shift into level a+r. -/
noncomputable section
namespace NewProof.Local.Family
open Matrix LiftingAudit

variable {R G ι : Type} [CommRing R] [TopologicalSpace R]
  [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]
  {π : R} {w d t : ℕ} {σ₀ : G →* GL ι R}

theorem conditions (F : Family π w d t σ₀) (σ : G →* GL ι R) (hs : σ ∈ F.members) :
    ∃ L : Lattice π t σ, ∀ r ≤ w,
      (∀ g (A : Matrix ι ι (PrincipalAdicQuotient π r)),
        (modRep π r σ g).val * A * (modRep π r σ g)⁻¹.val =
        (modRep π r σ₀ g).val * A * (modRep π r σ₀ g)⁻¹.val) ∧
      modCochain π r '' (L.Z : Set (Cochain G ι R)) =
        modCochain π r '' (F.lattice.Z : Set (Cochain G ι R)) ∧
      ∀ a, d ≤ a → ∀ z ∈ modCochain π r '' (L.Z : Set (Cochain G ι R)),
        ∃ τ ∈ F.members, ∀ g, (principalAdicMk π (a+r)).mapMatrix ((τ g).val * (σ g)⁻¹.val) =
          1 + principalMatrixShift π a r (z g) := by
  obtain ⟨L,hl⟩ := F.constant σ hs
  refine ⟨L,fun r hr => ⟨?_,hl r hr,?_⟩⟩
  · intro g A
    have h : modRep π r σ g = modRep π r σ₀ g :=
      congrArg (GeneralLinearGroup.map (principalAdicReduce π hr)) (F.congr σ hs g)
    rw [h]
  · intro a ha z hz
    rw [hl r hr] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    obtain ⟨τ,ht,hc⟩ := F.correct σ hs a ha r hr y hy
    refine ⟨τ,ht,fun g => ?_⟩
    have he : principalMatrixShift π a r (modCochain π r y g) =
        (principalAdicMk π (a+r)).mapMatrix (π^a • y g) :=
      Matrix.ext fun i j => principalAdicShift_mk π a r (y g i j)
    rw [hc,he,map_add,map_one]

#print axioms conditions
end NewProof.Local.Family
