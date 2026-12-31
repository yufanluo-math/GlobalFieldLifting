module

public import BufferedLocalCochainLatticeQuotient433
public import PrincipalAdicFullLiftContinuous433

@[expose] public section


noncomputable section
namespace LiftingAudit
open Matrix Topology Filter
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {O I H : Type} [CommRing O] [IsDomain O] [Fintype I] [DecidableEq I]
  [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O] [TopologicalSpace H]
  (π : O) (Z : Submodule O (H → principalTraceZero I O))

def reducedLocalMatrixLattice433 (a : ℕ) :
    Submodule (ULift.{0} ℤ) (H → principalTraceZero I (PrincipalAdicQuotient π a)) where
  carrier := (localMatrixLatticeReduction433 π Z a).range
  zero_mem' := (localMatrixLatticeReduction433 π Z a).range.zero_mem
  add_mem' := (localMatrixLatticeReduction433 π Z a).range.add_mem
  smul_mem' k x hx := by
    obtain ⟨n⟩ := k
    exact (localMatrixLatticeReduction433 π Z a).range.zsmul_mem hx n

local notation "Y[" a "]" => reducedLocalMatrixLattice433 π Z a
omit [IsDomain O] [IsTopologicalRing O] [CompactSpace O] [T2Space O] in
theorem reducedLocalMatrixLattice_locallyConstant433 (a : ℕ) (adic : IsAdic (principalAdicIdeal π))
    (cont : ∀ f ∈ Z, Continuous f) (z : Y[a]) : IsLocallyConstant z.val := by
  obtain ⟨s,hs⟩ := z.property
  have hc := cont s.val s.property
  rw [← hs]
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  have entry (i j : I) : ∀ᶠ y in 𝓝 x,
      principalAdicMk π a ((s.val y).val i j) = principalAdicMk π a ((s.val x).val i j) :=
    (IsLocallyConstant.iff_eventually_eq _).1
      ((commonError_adicMk_locallyConstant433 π adic a).comp_continuous
        ((continuous_apply_apply i j).comp ((show Continuous (fun x : principalTraceZero I O => (x.val : Matrix I I O)) from continuous_subtype_val).comp hc))) x
  have allEntries := Filter.eventually_all.2 fun i => Filter.eventually_all.2 (entry i)
  filter_upwards [allEntries] with y hy
  exact Subtype.ext (Matrix.ext hy)

theorem reducedLocalMatrixLattice_lifting433 (a b : ℕ) (nonzero : π ≠ 0)
    (cont : ∀ f ∈ Z, Continuous f)
    (sat : ∀ f : H → principalTraceZero I O, Continuous f → π^a • f ∈ Z → f ∈ Z) :
    (∀ z : Y[a+b], (∀ h, traceZeroMap (principalAdicReduce π (Nat.le_add_right a b)) (z.val h) = 0) ↔
      ∃ y : Y[b], ∀ h, principalTraceZeroShift π a b (y.val h) = z.val h) ∧
    (∀ z : Y[a], ∃ y : Y[a+b], ∀ h, traceZeroMap (principalAdicReduce π (Nat.le_add_right a b)) (y.val h) = z.val h) := by
  obtain ⟨_,_,onto,ker⟩ := localContinuousMatrixLattice_exact433 (I := I) π nonzero a b Z cont sat
  constructor
  · intro z
    constructor
    · intro zero
      obtain ⟨y,hy,eq⟩ := (ker z.val z.property).mp (funext zero)
      exact ⟨⟨y,hy⟩,fun h => congrFun eq h⟩
    · rintro ⟨y,eq⟩
      exact fun h => congrFun ((ker z.val z.property).mpr ⟨y.val,y.property,funext eq⟩) h
  · intro z
    have mem : z.val ∈ localMatrixLatticeValues433 π Z a := z.property
    rw [← onto] at mem
    obtain ⟨y,hy,eq⟩ := mem
    exact ⟨⟨y,hy⟩,fun h => congrFun eq h⟩

#print axioms reducedLocalMatrixLattice_locallyConstant433
#print axioms reducedLocalMatrixLattice_lifting433
end LiftingAudit
end
