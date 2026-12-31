module

public import NewProof.LocalSaturation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The generator construction also applies to a possibly infinite tuple
provided its direction modules are finite. This allows all of inertia
to be kept simultaneously in the fixed-inertia construction. -/
noncomputable section
namespace NewProof.Local.GeneratorFamily
open Matrix LiftingAudit

variable {R G ι β : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [IsTopologicalRing R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [Fintype ι] [DecidableEq ι]
  {π : R} {w d t : ℕ} {gen : β → G} {σ₀ : G →* GL ι R}
  [IsAdicComplete (principalAdicIdeal π) R] (F : GeneratorFamily π w d t gen σ₀)
  (hp : π ≠ 0) (hi : IsAdic (principalAdicIdeal π))

def latticeOfFinite (hp : π ≠ 0) (hi : IsAdic (principalAdicIdeal π))
    (σ : G →* GL ι R) (hs : σ ∈ F.members) (hf : Module.Finite R (F.L σ hs)) :
    Lattice π t σ := by
  have e := LinearEquiv.ofBijective (F.evaluate σ hs) (F.evaluate_bijective hp hi σ hs)
  have hfin : Module.Finite R (F.source σ hs) := Module.Finite.equiv e.symm
  exact {
    Z := F.source σ hs
    finite := hfin
    free := Inertia.finite_free R _
    rank := e.finrank_eq.trans (F.dim σ hs)
    continuous := fun _ hz => hz.1.continuous
    trace := fun _ hz => hz.1.tr
    cocycle := fun _ hz => hz.1.cycle
    saturated := F.saturated_source hp hi σ hs
    cobound := fun B => ⟨matrixCobound_integral (F.continuous σ hs) B,F.cobound σ hs B⟩ }

def familyOfFinite (hp : π ≠ 0) (hi : IsAdic (principalAdicIdeal π))
    (hf : ∀ σ hs, Module.Finite R (F.L σ hs)) : Family π w d t σ₀ where
  deep := F.deep
  members := F.members
  center := F.center
  continuous := F.continuous
  det := F.det
  congr := fun _ hs g => DFunLike.congr_fun (F.congr_all hi hs le_rfl) g
  lattice := F.latticeOfFinite hp hi σ₀ F.center (hf σ₀ F.center)
  constant := fun σ hs =>
    ⟨F.latticeOfFinite hp hi σ hs (hf σ hs),F.constant_source hp hi σ hs⟩
  correct := F.correct_source hp hi

end NewProof.Local.GeneratorFamily
