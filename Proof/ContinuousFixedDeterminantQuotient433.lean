module

public import FixedDeterminantRepresentingQuotient433
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.Ring.Ideal

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix

set_option maxHeartbeats 2300000

variable {G n A B : Type*} [Group G] [Fintype n] [DecidableEq n] [CommRing A] [CommRing B]
variable [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace B]

/-- The quotient equivalence for actual fixed-determinant specializations
preserves the continuity required by a deformation functor. -/
def continuousFixedDeterminantQuotientEquiv
    (U : G →* GeneralLinearGroup n A) (δ : G →* Aˣ) :
    {ψ : (A ⧸ determinantRelationIdeal U δ) →+* B // Continuous ψ} ≃
      {φ : {φ : A →+* B //
        GeneralLinearGroup.det.comp ((GeneralLinearGroup.map φ).comp U) = (Units.map φ).comp δ} //
        Continuous φ.1} := by
  refine (fixedDeterminantQuotientEquiv U δ).subtypeEquiv ?_
  intro ψ
  exact (QuotientRing.isOpenQuotientMap_mk (determinantRelationIdeal U δ)).isQuotientMap.continuous_iff

omit [TopologicalSpace B] in
/-- The actual determinant quotient of a continuous framed representation
comes with a continuous framed representation. -/
theorem continuous_fixedDeterminantQuotientRepresentation [TopologicalSpace G]
    (U : G →* GeneralLinearGroup n A) (hU : Continuous U) (δ : G →* Aˣ) :
    Continuous (((GeneralLinearGroup.map (Ideal.Quotient.mk (determinantRelationIdeal U δ))).comp U) :
      G → GeneralLinearGroup n (A ⧸ determinantRelationIdeal U δ)) := by
  have hq := (QuotientRing.isOpenQuotientMap_mk (determinantRelationIdeal U δ)).continuous
  exact hq.generalLinearGroup_map.comp hU

#print axioms continuousFixedDeterminantQuotientEquiv
#print axioms continuous_fixedDeterminantQuotientRepresentation

end LiftingCharZero.PadicFixedDeterminant
