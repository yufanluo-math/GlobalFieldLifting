module

public import ActualAdicCompactContinuity

@[expose] public section


/-! Two continuous normalized determinant sections lifting the same original
matrix level differ by one locally constant, normalized trace-zero cochain. -/
noncomputable section
namespace LiftingAudit
open Matrix
variable {R I G : Type} [CommRing R] [IsDomain R] [Fintype I] [DecidableEq I]
  [Group G] [TopologicalSpace G] (π : R) (hπ : π ≠ 0) (m t : ℕ) (ht : t≤m)
local notation "E" => GL I (PrincipalAdicQuotient π (m+t))
local notation "T" => principalTraceZero I (PrincipalAdicQuotient π t)
local notation "inc" => principalTraceZeroExp π m t ht
local notation "drop" => GeneralLinearGroup.map (n := I) (principalAdicReduce π (Nat.le_add_right m t))

include hπ in
theorem bufferedActualSectionDifference433 (s s' : G → E)
    (hs : IsLocallyConstant s) (hs' : IsLocallyConstant s')
    (unit : s 1=1) (unit' : s' 1=1)
    (level : ∀ g, (drop) (s' g)=(drop) (s g))
    (det : ∀ g, GeneralLinearGroup.det (s' g)=GeneralLinearGroup.det (s g)) :
    ∃! f : G → T, IsLocallyConstant f ∧ f 1=0 ∧
      ∀ g, insertSectionCoefficient (inc) (f g) * s g = s' g := by
  have inject : Function.Injective (insertSectionCoefficient (principalTraceZeroExp (ι := I) π m t ht)) :=
    fun _ _ eq => congrArg Multiplicative.toAdd (principalTraceZeroExp_injective (ι := I) π hπ m t ht eq)
  have lift (g : G) : ∃ x : T, insertSectionCoefficient (inc) x = s' g * (s g)⁻¹ :=
    principalTraceZeroExp_exists π hπ m t ht _
      (by rw [map_mul,map_inv,level,mul_inv_cancel]) (by rw [map_mul,map_inv,det,mul_inv_cancel])
  choose f values using lift
  have words (g : G) : insertSectionCoefficient (inc) (f g)*s g=s' g := by rw [values,inv_mul_cancel_right]
  refine ⟨f,⟨?_,?_,words⟩,?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [hs.eventually_eq x,hs'.eventually_eq x] with y h h'
    exact inject ((values y).trans (by rw [h,h',←values x]))
  · apply inject
    change insertSectionCoefficient (inc) (f 1)=(inc) 1
    rw [values,unit,unit',inv_one,mul_one,map_one]
  · intro g hg
    exact funext fun x => inject (mul_right_cancel ((hg.2.2 x).trans (words x).symm))

#print axioms bufferedActualSectionDifference433
end LiftingAudit
end
