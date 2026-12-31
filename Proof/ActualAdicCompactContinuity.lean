module

public import ActualAdicCompactDefect
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section


/-! The trace-zero defects obtained from actual finite-level sections
are locally constant, as required in continuous compact cohomology. -/

namespace LiftingAudit

open Matrix

variable {R : Type*} [CommRing R] [IsDomain R] (π : R) (hπ : π ≠ 0)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (m t : ℕ) (ht : t ≤ m)
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (s : G → GL ι (PrincipalAdicQuotient π (m + t)))
  (hs : IsLocallyConstant s)

local notation "T" => principalTraceZero ι (PrincipalAdicQuotient π t)
local notation "ε" => (principalTraceZeroExp π m t ht)

include hπ hs in
theorem actual_global_defect_locallyConstant (c : G → G → T)
    (hc : ∀ g h, s g * s h = insertSectionCoefficient ε (c g h) * s (g * h)) :
    IsLocallyConstant (fun x : G × G => c x.1 x.2) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  have hfst := hs.comp_continuous (continuous_fst : Continuous (Prod.fst : G × G → G))
  have hsnd := hs.comp_continuous (continuous_snd : Continuous (Prod.snd : G × G → G))
  have hmul := hs.comp_continuous (continuous_fst.mul continuous_snd : Continuous fun p : G × G => p.1 * p.2)
  filter_upwards [hfst.eventually_eq y, hsnd.eventually_eq y, hmul.eventually_eq y] with x h₁ h₂ h₃
  have h' : insertSectionCoefficient ε (c x.1 x.2) * s (y.1 * y.2) =
      insertSectionCoefficient ε (c y.1 y.2) * s (y.1 * y.2) := by
    calc
      _ = insertSectionCoefficient ε (c x.1 x.2) * s (x.1 * x.2) := congrArg (_ * ·) h₃.symm
      _ = s x.1 * s x.2 := (hc _ _).symm
      _ = s y.1 * s y.2 := congrArg₂ (· * ·) h₁ h₂
      _ = _ := hc _ _
  have hinj := principalTraceZeroExp_injective (ι := ι) π hπ m t ht
  exact congrArg Multiplicative.toAdd (hinj (mul_right_cancel h'))

variable {U : Type*} [Group U] [TopologicalSpace U] (loc : U →* G) (hloc : Continuous loc)
  (σ : U →* GL ι (PrincipalAdicQuotient π (m + t)))
  (hσ : IsLocallyConstant (σ : U → GL ι (PrincipalAdicQuotient π (m + t))))

include hπ hs hloc hσ in
omit [IsTopologicalGroup G] in
theorem actual_marking_defect_locallyConstant (b : U → T)
    (hb : ∀ x, σ x = insertSectionCoefficient ε (b x) * s (loc x)) : IsLocallyConstant b := by
  apply (IsLocallyConstant.iff_eventually_eq b).mpr
  intro y
  have hres := hs.comp_continuous hloc
  filter_upwards [hσ.eventually_eq y, hres.eventually_eq y] with x h₁ h₂
  have h' : insertSectionCoefficient ε (b x) * s (loc y) =
      insertSectionCoefficient ε (b y) * s (loc y) :=
    (congrArg (insertSectionCoefficient ε (b x) * ·) h₂.symm).trans
      ((hb x).symm.trans (h₁.trans (hb y)))
  have hinj := principalTraceZeroExp_injective (ι := ι) π hπ m t ht
  exact congrArg Multiplicative.toAdd (hinj (mul_right_cancel h'))

#print axioms actual_global_defect_locallyConstant
#print axioms actual_marking_defect_locallyConstant

end LiftingAudit
