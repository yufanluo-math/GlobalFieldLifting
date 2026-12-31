module

public import Mathlib

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix

set_option maxHeartbeats 2300000

variable {G n A B : Type*} [Group G] [Fintype n] [DecidableEq n] [CommRing A] [CommRing B]

/-- The actual quotient relations that impose a chosen determinant
character on a framed representation. -/
def determinantRelationIdeal (U : G →* GeneralLinearGroup n A) (δ : G →* Aˣ) : Ideal A :=
  Ideal.span (Set.range fun g => (GeneralLinearGroup.det (U g) : A) - (δ g : A))

/-- An actual base change of the framed matrices has the required
determinant precisely when its coefficient map kills the determinant
relations. -/
theorem determinantRelationIdeal_le_ker_iff
    (U : G →* GeneralLinearGroup n A) (δ : G →* Aˣ) (φ : A →+* B) :
    determinantRelationIdeal U δ ≤ RingHom.ker φ ↔
      GeneralLinearGroup.det.comp ((GeneralLinearGroup.map φ).comp U) = (Units.map φ).comp δ := by
  unfold determinantRelationIdeal
  rw [Ideal.span_le]
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    change GeneralLinearGroup.det (GeneralLinearGroup.map φ (U g)) = Units.map φ (δ g)
    rw [GeneralLinearGroup.map_det]
    apply Units.ext
    have hg := h (Set.mem_range_self g)
    change φ ((GeneralLinearGroup.det (U g) : A) - (δ g : A)) = 0 at hg
    exact sub_eq_zero.mp ((map_sub φ _ _).symm ▸ hg)
  · intro h x hx
    obtain ⟨g, rfl⟩ := hx
    have hg : GeneralLinearGroup.det (GeneralLinearGroup.map φ (U g)) = Units.map φ (δ g) :=
      DFunLike.congr_fun h g
    rw [GeneralLinearGroup.map_det] at hg
    change φ ((GeneralLinearGroup.det (U g) : A) - (δ g : A)) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Units.val hg

/-- The quotient by determinant relations has exactly the actual ring
specializations which impose the fixed determinant on the framed matrices. -/
def fixedDeterminantQuotientEquiv
    (U : G →* GeneralLinearGroup n A) (δ : G →* Aˣ) :
    ((A ⧸ determinantRelationIdeal U δ) →+* B) ≃
      {φ : A →+* B //
        GeneralLinearGroup.det.comp ((GeneralLinearGroup.map φ).comp U) = (Units.map φ).comp δ} where
  toFun ψ := by
    let φ := ψ.comp (Ideal.Quotient.mk (determinantRelationIdeal U δ))
    refine ⟨φ, (determinantRelationIdeal_le_ker_iff U δ φ).mp ?_⟩
    intro x hx
    change ψ (Ideal.Quotient.mk _ x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  invFun φ := Ideal.Quotient.lift _ φ.1
    ((determinantRelationIdeal_le_ker_iff U δ φ.1).mpr φ.2)
  left_inv ψ := by
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  right_inv φ := by
    apply Subtype.ext
    apply RingHom.ext
    intro x
    rfl

#print axioms determinantRelationIdeal_le_ker_iff
#print axioms fixedDeterminantQuotientEquiv

end LiftingCharZero.PadicFixedDeterminant
