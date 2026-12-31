module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Instances.Matrix

@[expose] public section


/-! The compact matrix group obtained by imposing the determinant and
residual joint-image equalities. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R A X ι : Type*} [CommRing R] [CommRing A] [Group X] [Fintype ι] [DecidableEq ι]
  (red : R →+* A) (determinant : X →* Rˣ) (J : Subgroup (GL ι A × X))

def compactMatrixPullback : Subgroup (GL ι R × X) :=
  J.comap ((GeneralLinearGroup.map red).prodMap (MonoidHom.id X)) ⊓
    (GeneralLinearGroup.det.comp (MonoidHom.fst (GL ι R) X)).eqLocus
      (determinant.comp (MonoidHom.snd (GL ι R) X))

theorem mem_compactMatrixPullback (x : GL ι R × X) :
    x ∈ compactMatrixPullback red determinant J ↔
      (GeneralLinearGroup.map red x.1, x.2) ∈ J ∧ GeneralLinearGroup.det x.1 = determinant x.2 :=
  Iff.rfl

variable [TopologicalSpace R] [TopologicalSpace A] [TopologicalSpace X] [IsTopologicalRing R]

theorem generalLinearDet_continuous : Continuous (GeneralLinearGroup.det : GL ι R →* Rˣ) :=
  Matrix.GeneralLinearGroup.continuous_det

theorem compactMatrixPullback_isClosed [T2Space R]
    (hred : Continuous (GeneralLinearGroup.map (n := ι) red)) (hd : Continuous determinant)
    (hJ : IsClosed (J : Set (GL ι A × X))) :
    IsClosed (compactMatrixPullback red determinant J : Set (GL ι R × X)) :=
  (hJ.preimage ((hred.comp continuous_fst).prodMk continuous_snd)).inter
    (isClosed_eq (generalLinearDet_continuous.comp continuous_fst) (hd.comp continuous_snd))

theorem compactMatrixPullback_isCompact [T2Space R] [CompactSpace R] [CompactSpace X]
    (hred : Continuous (GeneralLinearGroup.map (n := ι) red)) (hd : Continuous determinant)
    (hJ : IsClosed (J : Set (GL ι A × X))) :
    IsCompact (compactMatrixPullback red determinant J : Set (GL ι R × X)) := by
  let : CompactSpace (Matrix ι ι R) := inferInstanceAs (CompactSpace (ι → ι → R))
  let : T1Space (Matrix ι ι R) := inferInstanceAs (T1Space (ι → ι → R))
  let : CompactSpace (GL ι R) := inferInstanceAs (CompactSpace (Matrix ι ι R)ˣ)
  exact (compactMatrixPullback_isClosed red determinant J hred hd hJ).isCompact

#print axioms generalLinearDet_continuous
#print axioms compactMatrixPullback_isCompact

end LiftingAudit
