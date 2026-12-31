module

public import BufferedActualDefectChange

@[expose] public section


/-! A determinant-one congruence correction is invisible at every lower
precision. This includes the action on the residual trace-zero layer. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I] (π : R)

private theorem principalAdicReduce_comp' {d m n : ℕ} (hd : d ≤ m) (hm : m ≤ n) :
    (principalAdicReduce π hd).comp (principalAdicReduce π hm) = principalAdicReduce π (hd.trans hm) := by
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem traceZeroInsertion_reduces_below (m t : ℕ) (ht : t ≤ m) {d : ℕ} (hd : d ≤ m)
    (x : principalTraceZero I (PrincipalAdicQuotient π t)) :
    GeneralLinearGroup.map (principalAdicReduce π (hd.trans (Nat.le_add_right m t)))
      (insertSectionCoefficient (principalTraceZeroExp π m t ht) x) = 1 := by
  let low := principalAdicReduce π hd
  let mid := principalAdicReduce π (Nat.le_add_right m t)
  let y := insertSectionCoefficient (principalTraceZeroExp π m t ht) x
  have hmid : GeneralLinearGroup.map mid y = 1 := principalMatrixExp_reduces π m t ht x.val
  change GeneralLinearGroup.map (principalAdicReduce π (hd.trans (Nat.le_add_right m t))) y = 1
  rw [← principalAdicReduce_comp' π hd (Nat.le_add_right m t), GeneralLinearGroup.map_comp,
    GeneralLinearGroup.map_comp_apply]
  exact (congrArg (GeneralLinearGroup.map low) hmid).trans (map_one _)

variable {G : Type*}

theorem traceZeroSectionCorrection_reduces_below (m t : ℕ) (ht : t ≤ m) {d : ℕ} (hd : d ≤ m)
    (s : G → GL I (PrincipalAdicQuotient π (m + t)))
    (h : G → principalTraceZero I (PrincipalAdicQuotient π t)) (g : G) :
    GeneralLinearGroup.map (principalAdicReduce π (hd.trans (Nat.le_add_right m t)))
      (sectionCorrect (principalTraceZeroExp π m t ht) s h g) =
    GeneralLinearGroup.map (principalAdicReduce π (hd.trans (Nat.le_add_right m t))) (s g) :=
  sectionCorrect_projection _ s _ (traceZeroInsertion_reduces_below π m t ht hd) h g

theorem traceZeroSectionCorrection_preserves_det [IsDomain R] (hπ : π ≠ 0) (m t : ℕ) (ht : t ≤ m)
    (s : G → GL I (PrincipalAdicQuotient π (m + t)))
    (h : G → principalTraceZero I (PrincipalAdicQuotient π t)) (g : G) :
    GeneralLinearGroup.det (sectionCorrect (principalTraceZeroExp π m t ht) s h g) =
      GeneralLinearGroup.det (s g) :=
  sectionCorrect_projection _ s _ (fun x => (principalTraceZeroExp_one π hπ m t ht x).2) h g

#print axioms traceZeroSectionCorrection_reduces_below
#print axioms traceZeroSectionCorrection_preserves_det

end LiftingAudit
