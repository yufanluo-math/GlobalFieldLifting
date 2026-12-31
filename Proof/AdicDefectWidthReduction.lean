module

public import PrincipalAdicDepthTransition
public import MarkedSectionCorrection
public import TraceZeroCoefficientExact

@[expose] public section


/-! Compatible sections compute the lower-width defect by actual
coefficient reduction. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
  (π : R) (m u t : ℕ) (hu : u ≤ t) (ht : t ≤ m)

local notation "r" => (principalAdicReduce π hu)
local notation "p" => (principalAdicReduce π (Nat.add_le_add_left hu m))
local notation "τ" => (principalTraceZero I (PrincipalAdicQuotient π t))
local notation "Jt" => (principalTraceZeroExp π m t ht)
local notation "Ju" => (principalTraceZeroExp π m u (hu.trans ht))

theorem principalAdicShift_width_reduction (x : PrincipalAdicQuotient π t) :
    p (principalAdicShift π m t x) = principalAdicShift π m u (r x) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  change p (principalAdicShift π m t (principalAdicMk π t x)) =
    principalAdicShift π m u (principalAdicMk π u x)
  simp only [principalAdicShift_mk]
  rfl

theorem principalTraceZeroExp_width_reduction (X : τ) :
    GeneralLinearGroup.map p (insertSectionCoefficient Jt X) =
      insertSectionCoefficient Ju (traceZeroMap r X) := by
  apply Units.ext
  change (p).mapMatrix (1 + principalMatrixShift π m t X.val) =
    1 + principalMatrixShift π m u ((r).mapMatrix X.val)
  rw [map_add, map_one]
  exact congrArg ((1 : Matrix I I (PrincipalAdicQuotient π (m + u))) + ·)
    (Matrix.ext fun i j => principalAdicShift_width_reduction π m u t hu (X.val i j))

variable {G : Type*} [Group G] (s : G → GL I (PrincipalAdicQuotient π (m + t)))

theorem globalDefect_width_reduction (c : G → G → τ)
    (hc : ∀ g h, s g * s h = insertSectionCoefficient Jt (c g h) * s (g * h)) (g h : G) :
    GeneralLinearGroup.map p (s g) * GeneralLinearGroup.map p (s h) =
      insertSectionCoefficient Ju (traceZeroMap r (c g h)) * GeneralLinearGroup.map p (s (g * h)) := by
  have he := congrArg (GeneralLinearGroup.map p) (hc g h)
  rw [map_mul, map_mul, principalTraceZeroExp_width_reduction] at he
  exact he

theorem markingDefect_width_reduction {H : Type*} [Group H] (loc : H →* G)
    (σ : H →* GL I (PrincipalAdicQuotient π (m + t))) (b : H → τ)
    (hb : ∀ x, σ x = insertSectionCoefficient Jt (b x) * s (loc x)) (x : H) :
    GeneralLinearGroup.map p (σ x) =
      insertSectionCoefficient Ju (traceZeroMap r (b x)) * GeneralLinearGroup.map p (s (loc x)) := by
  have he := congrArg (GeneralLinearGroup.map p) (hb x)
  rw [map_mul, principalTraceZeroExp_width_reduction] at he
  exact he

#print axioms globalDefect_width_reduction
#print axioms markingDefect_width_reduction

end LiftingAudit
