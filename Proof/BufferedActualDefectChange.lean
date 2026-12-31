module

public import ActualAdicCompactDefect
public import PrincipalAdicDepthTransition

@[expose] public section


/-! Actual square-zero matrix corrections at buffer depth change the
global and local defects by the indicated final-layer representatives. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] (π : R) (a b : ℕ)

def lastTraceZeroInclusion :
    principalTraceZero ι (PrincipalAdicQuotient π 1) →+
      principalTraceZero ι (PrincipalAdicQuotient π (b + 1)) where
  toFun X := ⟨principalMatrixShift π b 1 X.val, by
    change (principalMatrixShift π b 1 X.val).trace = 0
    rw [principalMatrixShift_trace, show X.val.trace = 0 from X.prop, map_zero]⟩
  map_zero' := Subtype.ext (principalMatrixShift_zero π b 1)
  map_add' X Y := Subtype.ext (principalMatrixShift_add π b 1 X.val Y.val)

variable (ha : b + 1 ≤ a)

include ha in
private theorem one_le_buffered_height : 1 ≤ a + b := by omega

local notation "Τ" => principalTraceZero ι (PrincipalAdicQuotient π 1)
local notation "W" => principalTraceZero ι (PrincipalAdicQuotient π (b + 1))
local notation "last" => (lastTraceZeroInclusion π b)
local notation "J" => (principalTraceZeroExp π a (b + 1) ha)
local notation "J₁" => (principalTraceZeroExp π (a + b) 1 (one_le_buffered_height a b ha))

theorem bufferedTraceZeroExp_comp (x : Τ) :
    insertSectionCoefficient J (last x) = insertSectionCoefficient J₁ x :=
  principalMatrixExp_comp_last π a b ha x.val

variable {G : Type*} [Group G] (s : G → GL ι (PrincipalAdicQuotient π (a + b + 1)))

local notation "act" => (principalSectionAction π a (b + 1) s)

/-- If the wide cochain differential is in the final coefficient layer,
the corrected global defect is the old defect plus this final-layer term. -/
theorem buffered_actual_global_defect_change (h : G → W) (c u : G → G → Τ)
    (hc : ∀ g k, s g * s k = insertSectionCoefficient J₁ (c g k) * s (g * k))
    (hu : ∀ g k, sectionOneDifferential act h g k = last (u g k)) (g k : G) :
    sectionCorrect J s h g * sectionCorrect J s h k =
      insertSectionCoefficient J₁ (c g k + u g k) * sectionCorrect J s h (g * k) := by
  have hw x y : s x * s y = insertSectionCoefficient J (last (c x y)) * s (x * y) :=
    (hc x y).trans (congrArg (· * s (x * y)) (bufferedTraceZeroExp_comp π a b ha (c x y)).symm)
  have hconj := principalSectionAction_conj π a (b + 1) ha s
  have hc' := sectionCorrect_defect J s act hconj (fun x y => last (c x y)) hw h g k
  have hsum : last (c g k) + sectionOneDifferential act h g k = last (c g k + u g k) := by
    rw [hu, map_add]
  exact hc'.trans (congrArg (· * sectionCorrect J s h (g * k))
    ((congrArg (insertSectionCoefficient J) hsum).trans (bufferedTraceZeroExp_comp π a b ha _)))

variable {U : Type*} [Group U] (loc : U →* G) (σ : U →* GL ι (PrincipalAdicQuotient π (a + b + 1)))

/-- The corrected marking changes the local discrepancy by the negative
of the final-layer difference of the wide cochain and local choice. -/
theorem buffered_actual_local_defect_change (h : G → W) (z : U → W) (d t : U → Τ)
    (hd : ∀ x, σ x = insertSectionCoefficient J₁ (d x) * s (loc x))
    (ht : ∀ x, h (loc x) - z x = last (t x)) (x : U) :
    insertSectionCoefficient J (z x) * σ x =
      insertSectionCoefficient J₁ (d x - t x) * sectionCorrect J s h (loc x) := by
  have hw y : σ y = insertSectionCoefficient J (last (d y)) * s (loc y) :=
    (hd y).trans (congrArg (· * s (loc y)) (bufferedTraceZeroExp_comp π a b ha (d y)).symm)
  have hd' := marked_local_correct J s loc σ (fun y => last (d y)) hw h z x
  have hdiff : last (d x) + z x - h (loc x) = last (d x - t x) := by
    rw [map_sub, ← ht]
    abel
  exact hd'.trans (congrArg (· * sectionCorrect J s h (loc x))
    ((congrArg (insertSectionCoefficient J) hdiff).trans (bufferedTraceZeroExp_comp π a b ha _)))

#print axioms buffered_actual_global_defect_change
#print axioms buffered_actual_local_defect_change

end LiftingAudit
