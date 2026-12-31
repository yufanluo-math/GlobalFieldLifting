module

public import TraceZeroRepCoefficientSequence
public import AdicDefectWidthReduction

@[expose] public section


/-! The width-reduction map on the actual conjugation representations
of a common lower-level matrix representation. -/

noncomputable section

namespace LiftingAudit

open CategoryTheory Matrix

variable {R I G : Type} [CommRing R] [Fintype I] [DecidableEq I] [Group G]
  (π : R) {m u t : ℕ} (hu : u ≤ t) (ht : t ≤ m)
  (P : G →* GL I (PrincipalAdicQuotient π m))

local notation "r" => (principalAdicReduce π hu)

private theorem width_reduces_conjugator (g : G) :
    GeneralLinearGroup.map r (GeneralLinearGroup.map (principalAdicReduce π ht) (P g)) =
      GeneralLinearGroup.map (principalAdicReduce π (hu.trans ht)) (P g) := by
  have hc : (r).comp (principalAdicReduce π ht) = principalAdicReduce π (hu.trans ht) := by
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, hc]

def principalLowerActionWidthMap : principalLowerAction π ht P ⟶
    principalLowerAction π (hu.trans ht) P :=
  Rep.ofHom ⟨{
    toFun := traceZeroMap r
    map_add' := map_add (traceZeroMap r)
    map_smul' := fun a x => by cases a with | up i => exact map_zsmul (traceZeroMap r) i x }, by
    intro g
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    let A := GeneralLinearGroup.map (principalAdicReduce π ht) (P g)
    let B := GeneralLinearGroup.map (principalAdicReduce π (hu.trans ht)) (P g)
    change (r).mapMatrix (A.val * X.val * (A⁻¹).val) =
      B.val * (r).mapMatrix X.val * (B⁻¹).val
    have hc : GeneralLinearGroup.map r A = B := width_reduces_conjugator π hu ht P g
    have hi : GeneralLinearGroup.map r A⁻¹ = B⁻¹ := (map_inv (GeneralLinearGroup.map r) A).trans (congrArg Inv.inv hc)
    rw [map_mul, map_mul]
    exact congrArg₂ (· * ·) (congrArg (fun C : GL I (PrincipalAdicQuotient π u) => C.val * (r).mapMatrix X.val) hc)
      (congrArg Units.val hi)⟩

theorem principalLowerActionWidthMap_apply (X : principalTraceZero I (PrincipalAdicQuotient π t)) :
    (principalLowerActionWidthMap π hu ht P).hom X = traceZeroMap r X := rfl

#print axioms principalLowerActionWidthMap_apply

end LiftingAudit
