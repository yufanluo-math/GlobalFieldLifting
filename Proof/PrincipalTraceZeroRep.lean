module

public import ActualAdicCompactDefect
public import GroundTheory.ProfiniteCohomology.ContinuousCochains

@[expose] public section


/-! The coefficient module for the actual determinant-fixed lift is the
discrete trace-zero representation afforded by the reduced lower layer. -/

noncomputable section

namespace LiftingAudit

open Matrix CategoryTheory GroundTheory.ProfCoh

variable {R ι G : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Group G]

private def traceZeroConjugationLinear (A : GL ι R) :
    Module.End (ULift.{0} ℤ) (principalTraceZero ι R) where
  toFun := traceZeroConjugation A
  map_add' := map_add (traceZeroConjugation A)
  map_smul' q x := by
    cases q with
    | up n => exact map_zsmul (traceZeroConjugation A) n x

def traceZeroRepresentation (P : G →* GL ι R) :
    Representation (ULift.{0} ℤ) G (principalTraceZero ι R) where
  toFun g := traceZeroConjugationLinear (P g)
  map_one' := by
    rw [map_one P]
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change (1 : Matrix ι ι R) * X.val * 1 = X.val
    rw [one_mul, mul_one]
  map_mul' g h := by
    rw [map_mul P]
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    change (P g * P h).val * X.val * ((P g * P h)⁻¹).val =
      (P g).val * ((P h).val * X.val * (P h)⁻¹.val) * (P g)⁻¹.val
    rw [_root_.mul_inv_rev]
    change ((P g).val * (P h).val) * X.val * ((P h)⁻¹.val * (P g)⁻¹.val) = _
    simp only [mul_assoc]

abbrev traceZeroRep (P : G →* GL ι R) : Rep (ULift.{0} ℤ) G := Rep.of (traceZeroRepresentation P)

theorem traceZeroRep_apply (P : G →* GL ι R) (g : G) (x : principalTraceZero ι R) :
    (traceZeroRep P).ρ g x = traceZeroConjugation (P g) x := rfl

theorem traceZeroRep_isDiscrete [TopologicalSpace G] (P : G →* GL ι R)
    (hP : IsLocallyConstant (P : G → GL ι R)) : IsDiscreteRep (traceZeroRep P) where
  isOpen_stabilizer x := (hP.comp (fun A => traceZeroConjugation A x)).isOpen_fiber x

variable (π : R) {m t : ℕ} (ht : t ≤ m)
  (P : G →* GL ι (PrincipalAdicQuotient π m))

abbrev principalLowerAction : Rep (ULift.{0} ℤ) G :=
  traceZeroRep ((GeneralLinearGroup.map (principalAdicReduce π ht)).comp P)

theorem principalLowerAction_isDiscrete [TopologicalSpace G]
    (hP : IsLocallyConstant (P : G → GL ι (PrincipalAdicQuotient π m))) :
    IsDiscreteRep (principalLowerAction π ht P) :=
  traceZeroRep_isDiscrete _ (hP.comp (GeneralLinearGroup.map (principalAdicReduce π ht)))

private theorem principalAdicReduce_comp {a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d) :
    (principalAdicReduce π hab).comp (principalAdicReduce π hbd) = principalAdicReduce π (hab.trans hbd) := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem principalSectionAction_eq_lower (s : G → GL ι (PrincipalAdicQuotient π (m + t)))
    (hp : ∀ g, GeneralLinearGroup.map (principalAdicReduce π (Nat.le_add_right m t)) (s g) = P g)
    (g : G) (x : principalTraceZero ι (PrincipalAdicQuotient π t)) :
    principalSectionAction π m t s g x = (principalLowerAction π ht P).ρ g x := by
  change traceZeroConjugation (GeneralLinearGroup.map (principalAdicReduce π (Nat.le_add_left t m)) (s g)) x =
    traceZeroConjugation (GeneralLinearGroup.map (principalAdicReduce π ht) (P g)) x
  have h := GeneralLinearGroup.map_comp_apply (principalAdicReduce π (Nat.le_add_right m t))
    (principalAdicReduce π ht) (s g)
  rw [← GeneralLinearGroup.map_comp, principalAdicReduce_comp, hp] at h
  exact congrArg (fun A => traceZeroConjugation A x) h

#print axioms traceZeroRep_isDiscrete
#print axioms principalSectionAction_eq_lower

end LiftingAudit
