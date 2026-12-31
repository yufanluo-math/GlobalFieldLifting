module

public import NewProof.LocalFamily
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! At a complex place the group is trivial. The singleton family
works from the prescribed width itself. -/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit

variable {R G ι : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [TopologicalSpace R] [Group G] [TopologicalSpace G] [Subsingleton G]
  [Fintype ι] [DecidableEq ι]

def complexLattice (π : R) (hp : π ≠ 0) (σ : G →* GL ι R) : Lattice π 0 σ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  refine {
    Z := ⊥
    finite := inferInstance
    free := inferInstance
    rank := by simp
    continuous := ?_
    trace := ?_
    cocycle := ?_
    saturated := ?_
    cobound := ?_ }
  · intro z hz
    rw [Submodule.mem_bot] at hz
    rw [hz]
    exact continuous_const
  · intro z hz g
    rw [Submodule.mem_bot] at hz
    simp [hz]
  · intro z hz g t
    rw [Submodule.mem_bot] at hz
    simp [hz]
  · intro z hz
    rw [Submodule.mem_bot] at hz ⊢
    exact smul_right_injective (Cochain G ι R) hp (hz.trans (smul_zero π).symm)
  · intro B
    rw [Submodule.mem_bot]
    funext g
    simp [matrixCobound,Subsingleton.elim g (1 : G)]

def complex_family (π : R) (hp : π ≠ 0) (σ : G →* GL ι R) (w : ℕ) :
    Family π w w 0 σ where
  deep := le_rfl
  members := {σ}
  center := rfl
  continuous := by
    intro τ _
    have h : (τ : G → GL ι R) = fun _ => 1 := funext fun g => by
      rw [Subsingleton.elim g (1 : G),map_one]
    rw [h]
    exact continuous_const
  det := by rintro _ rfl _; rfl
  congr := by rintro _ rfl _; rfl
  lattice := complexLattice π hp σ
  constant := by rintro _ rfl; exact ⟨_,fun _ _ => rfl⟩
  correct := by
    rintro _ rfl a _ r _ z hz
    have h : z = 0 := hz
    refine ⟨_,rfl,?_⟩
    intro g
    simp [h]

#print axioms complex_family
end NewProof.Local
