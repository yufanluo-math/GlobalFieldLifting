module

public import NewProof.WindowData

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Independence of the section in (2.3) and the map between the two
lifting problems. No divisibility of a quotient group is used. -/
noncomputable section
namespace NewProof.Window.Family.Problem
open Matrix LiftingAudit ContinuousCompactObstruction ContinuousRingLowDegree
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 6400
set_option maxHeartbeats 3700000
set_option linter.unusedSectionVars false

variable {R I G V : Type} [CommRing R] [Fintype I] [DecidableEq I]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
  {π : R} {l a m : ℕ} {F : Family π I G L l} {D : F.Problem m}

local notation "A" n => PrincipalAdicQuotient π n
local notation "T" => principalTraceZero I (A l)
local notation "ε" => principalTraceZeroExp π m l D.width
local notation "inc" => insertSectionCoefficient (ε)

section Class
variable [IsDomain R]

theorem independent (hπ : π ≠ 0) {s s' : D.Section} {z z' : F.cycles}
    (h : Computes s z) (h' : Computes s' z') : F.cl z' = F.cl z := by
  obtain ⟨f, ⟨hf, _, corr⟩, _⟩ := bufferedActualSectionDifference433
    π hπ m l D.width s.s s'.s s.lc s'.lc s.unit s'.unit
    (fun g => (s'.proj g).trans (s.proj g).symm)
    (fun g => (s'.det g).trans (s.det g).symm)
  have inj : Function.Injective (inc : T → _) :=
    fun _ _ eq => congrArg Multiplicative.toAdd
      (principalTraceZeroExp_injective (ι := I) π hπ m l D.width eq)
  have val : sectionCorrect (ε) s.s f = s'.s := funext corr
  have hg := sectionCorrect_defect (ε) s.s (principalSectionAction π m l s.s)
    (principalSectionAction_conj π m l D.width s.s) (fun g h => z.val.1 (g,h)) h.glob f
  have hz : z' = z + F.d (⟨f, hf.continuous⟩, 0) := by
    apply Subtype.ext
    apply Prod.ext
    · apply ContinuousMap.ext
      rintro ⟨g,u⟩
      have hh := hg g u
      rw [val] at hh
      change z'.val.1 (g,u) = z.val.1 (g,u) + (adjoint F.Q g (f u) - f (g*u) + f g)
      rw [← common_action s]
      exact inj (mul_right_cancel ((h'.glob g u).symm.trans hh))
    · funext v
      apply ContinuousMap.ext
      intro x
      have eq : inc (z'.val.2 v x + f (F.loc v x)) * s.s (F.loc v x) =
          inc (z.val.2 v x) * s.s (F.loc v x) := by
        rw [show inc (z'.val.2 v x + f (F.loc v x)) =
            inc (z'.val.2 v x) * inc (f (F.loc v x)) from map_mul (ε) _ _,
          mul_assoc, corr, ← h'.loc, ← h.loc]
      have hd := eq_sub_of_add_eq (inj (mul_right_cancel eq))
      change z'.val.2 v x = z.val.2 v x +
        (-f (F.loc v x) - (adjoint F.Q (F.loc v x) 0 - 0))
      rw [map_zero, sub_zero, sub_zero, ← sub_eq_add_neg]
      exact hd
  rw [hz, map_add]
  have zero : F.cl (F.d (⟨f, hf.continuous⟩, 0)) = 0 :=
    NewProof.ConeClass.cl_bdy _ _ _ _ _ _ _ _ _ _
  rw [zero, add_zero]

variable (D) (hπ : π ≠ 0) (i : I)
def obstruction : F.H2c := F.cl (exists_cycle hπ (D.has_section i).some).choose

theorem class_eq {s : D.Section} {z : F.cycles} (h : Computes s z) :
    D.obstruction hπ i = F.cl z :=
  independent hπ h (exists_cycle hπ (D.has_section i).some).choose_spec

#print axioms independent
#print axioms class_eq
end Class

end NewProof.Window.Family.Problem
end
