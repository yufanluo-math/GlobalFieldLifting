module

public import NewProof.SelmerCohomology
public import NewProof.SelmerDrop
public import NewProof.DiagonalInvariantBound
public import CompactMatrixCocycleBound
public import Mathlib.Topology.Algebra.Ring.Ideal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Transfer the compact matrix estimates to actual cohomology groups. -/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit

variable {R G I : Type} [CommRing R] [Group G] [TopologicalSpace G]
  [Fintype I] [DecidableEq I] {π : R} {j : ℕ}

/-- A choice of coordinates for the finite coefficient action. -/
structure Coordinates (A : Action R G) (ρ : G →* GL I R) (π : R) (j : ℕ) where
  coord : A.M ≃ₗ[R] (I → Coeff π j)
  equiv : ∀ g x, coord (A.act g x) =
    (GeneralLinearGroup.map (algebraMap R (Coeff π j)) (ρ g)).val *ᵥ coord x

namespace Coordinates
variable {A : Action R G} {ρ : G →* GL I R} (C : Coordinates A ρ π j)

lemma fixed (x : A.M) :
    C.coord x ∈ Diagonal.Fixed (fun g => (ρ g).val) (Coeff π j) ↔ x ∈ A.H0 := by
  rw [A.invariant_iff]
  change (∀ g, (GeneralLinearGroup.map (algebraMap R (Coeff π j)) (ρ g)).val *ᵥ C.coord x =
    C.coord x) ↔ _
  simp_rw [← C.equiv, C.coord.injective.eq_iff]

def fixedEquiv : A.H0 ≃ₗ[R] Diagonal.Fixed (fun g => (ρ g).val) (Coeff π j) :=
  (C.coord.submoduleMap A.H0).trans (LinearEquiv.ofEq _ _ (by
    ext x
    obtain ⟨x,rfl⟩ := C.coord.surjective x
    rw [C.fixed]
    constructor
    · rintro ⟨y,hy,eq⟩
      exact C.coord.injective eq ▸ hy
    · intro h
      exact ⟨x,h,rfl⟩))

def col (f : A.cycles) (g : G) : Matrix I Unit (Coeff π j) :=
  Matrix.replicateCol Unit (C.coord (f.val g))

lemma col_lc (f : A.cycles) : IsLocallyConstant (C.col f) :=
  f.property.1.comp (fun x => Matrix.replicateCol Unit (C.coord x))

lemma col_mul (f : A.cycles) (g h : G) :
    C.col f (g*h) = C.col f g +
      (GeneralLinearGroup.map (algebraMap R (Coeff π j)) (ρ g)).val * C.col f h := by
  rw [col, f.property.2, map_add,C.equiv,replicateCol_add,replicateCol_mulVec]
  rfl

lemma col_one (f : A.cycles) : C.col f 1 = 0 := by
  have e := C.col_mul f 1 1
  rw [one_mul,map_one,map_one,Units.val_one,Matrix.one_mul] at e
  exact add_right_cancel (e.symm.trans (zero_add _).symm)

lemma cobound (f : A.cycles) (b : ℕ) (v : I → Coeff π j)
    (eq : ∀ g, (algebraMap R (Coeff π j) π) ^ b • C.col f g =
      matrixCoboundaryFunction ((GeneralLinearGroup.map (algebraMap R (Coeff π j))).comp ρ) v g) :
    π ^ b • A.cl f = 0 := by
  rw [← map_smul,Action.zero_iff]
  refine ⟨C.coord.symm v,?_⟩
  intro g
  change A.act g (C.coord.symm v) - C.coord.symm v = π ^ b • f.val g
  apply C.coord.injective
  rw [map_sub,C.equiv,C.coord.apply_symm_apply,map_smul]
  apply Matrix.replicateCol_injective (ι := Unit)
  have h := eq g
  rw [← map_pow,IsScalarTower.algebraMap_smul] at h
  change (Matrix.replicateCol Unit
    ((GeneralLinearGroup.map (algebraMap R (Coeff π j)) (ρ g)).val *ᵥ v) -
    Matrix.replicateCol Unit v) = π ^ b • C.col f g
  rw [replicateCol_mulVec]
  exact h.symm

end Coordinates
#print axioms Coordinates.fixedEquiv
#print axioms Coordinates.cobound
end NewProof.Selmer
