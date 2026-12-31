module

public import BufferedActualSectionDifference433
public import SquareZeroDetSection

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The two congruence extensions for Lemma 2.2. All coefficient
maps are computed in the actual quotient rings. -/
noncomputable section
namespace NewProof.Window
open Matrix LiftingAudit
open scoped MatrixGroups
set_option maxRecDepth 5000

variable {R I G : Type} [CommRing R] [Fintype I] [DecidableEq I] [Group G]

/-- The adjoint action is linear over the coefficient ring even when the
residue characteristic divides the rank. -/
def adjoint (P : G →* GL I R) : G →* (principalTraceZero I R ≃ₗ[R] principalTraceZero I R) where
  toFun g :=
    { (traceZeroConjugation (P g)) with
      map_smul' := fun a x => by
        apply Subtype.ext
        change (P g).val * (a • x.val) * (P g)⁻¹.val =
          a • ((P g).val * x.val * (P g)⁻¹.val)
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  map_one' := by
    rw [map_one P]
    apply LinearEquiv.ext
    intro X
    apply Subtype.ext
    change (1 : Matrix I I R) * X.val * 1 = X.val
    rw [one_mul, mul_one]
  map_mul' g h := by
    rw [map_mul P]
    apply LinearEquiv.ext
    intro X
    apply Subtype.ext
    change (P g * P h).val * X.val * ((P g * P h)⁻¹).val =
      (P g).val * ((P h).val * X.val * (P h)⁻¹.val) * (P g)⁻¹.val
    rw [_root_.mul_inv_rev]
    change ((P g).val * (P h).val) * X.val * ((P h)⁻¹.val * (P g)⁻¹.val) = _
    simp only [mul_assoc]

theorem adjoint_continuous [TopologicalSpace G] (P : G →* GL I R)
    (hP : IsLocallyConstant (P : G → GL I R)) [TopologicalSpace (principalTraceZero I R)]
    [DiscreteTopology (principalTraceZero I R)] :
    Continuous (fun x : G × principalTraceZero I R => adjoint P x.1 x.2) := by
  apply IsLocallyConstant.continuous
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hs : IsLocallyConstant (Prod.snd : G × principalTraceZero I R → _) :=
    (IsLocallyConstant.of_discrete (id : principalTraceZero I R → _)).comp_continuous continuous_snd
  filter_upwards [(hP.comp_continuous continuous_fst).eventually_eq x, hs.eventually_eq x]
    with y h₁ h₂
  exact congrArg₂ (fun A v => traceZeroConjugation A v) h₁ h₂

variable (π : R)
local notation "A" n => PrincipalAdicQuotient π n

abbrev red {a m : ℕ} (h : a ≤ m) : GL I (A m) →* GL I (A a) :=
  GeneralLinearGroup.map (principalAdicReduce π h)

abbrev redU {a m : ℕ} (h : a ≤ m) : (A m)ˣ →* (A a)ˣ :=
  Units.map (principalAdicReduce π h).toMonoidHom

theorem reduce_comp {a m d : ℕ} (h : a ≤ m) (k : m ≤ d) :
    (principalAdicReduce π h).comp (principalAdicReduce π k) = principalAdicReduce π (h.trans k) := by
  apply RingHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem red_comp {a m d : ℕ} (h : a ≤ m) (k : m ≤ d) (X : GL I (A d)) :
    red π h (red π k X) = red π (h.trans k) X := by
  apply GeneralLinearGroup.ext
  exact fun i j => DFunLike.congr_fun (reduce_comp π h k) (X.val i j)

theorem redU_comp {a m d : ℕ} (h : a ≤ m) (k : m ≤ d) (X : (A d)ˣ) :
    redU π h (redU π k X) = redU π (h.trans k) X :=
  Units.ext (DFunLike.congr_fun (reduce_comp π h k) X.val)

theorem red_det {a m : ℕ} (h : a ≤ m) (X : GL I (A m)) :
    GeneralLinearGroup.det (red π h X) = redU π h (GeneralLinearGroup.det X) :=
  GeneralLinearGroup.map_det (principalAdicReduce π h) X

variable {a m l : ℕ}

theorem shift_shorten (ha : a ≤ m) (x : A l) :
    principalAdicReduce π (Nat.add_le_add_right ha l) (principalAdicShift π m l x) =
      principalAdicShift π a l (principalAdicMk π l (π ^ (m - a)) * x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [principalAdicShift_mk, ← map_mul, principalAdicShift_mk]
  change principalAdicMk π (a + l) (π ^ m * y) =
    principalAdicMk π (a + l) (π ^ a * (π ^ (m-a) * y))
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ha]

/-- Under the two trace-zero identifications the literal reduction of
the upper kernel acts by multiplication by the intervening power. -/
theorem kernel_shorten (ha : a ≤ m) (hl : l ≤ a) (x : principalTraceZero I (A l)) :
    red π (Nat.add_le_add_right ha l)
        (insertSectionCoefficient (principalTraceZeroExp π m l (hl.trans ha)) x) =
      insertSectionCoefficient (principalTraceZeroExp π a l hl)
        (principalAdicMk π l (π ^ (m - a)) • x) := by
  apply GeneralLinearGroup.ext
  intro i j
  change (principalAdicReduce π (Nat.add_le_add_right ha l)).mapMatrix
      (1 + principalMatrixShift π m l x.val) i j =
    (1 + principalMatrixShift π a l (principalAdicMk π l (π ^ (m - a)) • x.val)) i j
  rw [map_add, map_one, Matrix.add_apply, Matrix.add_apply]
  exact congrArg (_ + ·) (shift_shorten π ha (x.val i j))

#print axioms adjoint_continuous
#print axioms kernel_shorten
end NewProof.Window
end
