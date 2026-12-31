module

public import NewProof.SelmerTriples
public import IntegralTraceZeroMatrixAction
public import ElementaryTraceDualQuotient

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The integral adjoint and twisted dual actions

The scalar quotient represents the dual of the trace-zero lattice
integrally. The primal identification with the scalar quotient is
made only over the characteristic-zero field.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit LiftingAudit.ElementaryTraceDualQuotient Diagonal

variable {n R G : Type} [Fintype n] [DecidableEq n] [CommRing R] [Group G]

/-- The linear dual after choosing the inverse-different generator
and a coordinate in the Tate twist. -/
abbrev DualLattice (n R : Type) [Fintype n] [CommRing R] := principalTraceZero n R →ₗ[R] R

def dualMap (i : n) : (Idx i → R) →ₗ[R] DualLattice n R :=
  traceDual.comp (sectionM i)

lemma dual_project (i : n) (X : Matrix n n R) :
    dualMap i (project i X) = traceDual X := by
  obtain ⟨c,e⟩ := sectionM_project i X
  have h : traceDual (1 : Matrix n n R) = 0 := by
    ext z
    rw [traceDual_apply,Matrix.mul_one]
    exact z.prop
  change traceDual (sectionM i (project i X)) = _
  rw [e,map_add,map_smul,h,smul_zero,add_zero]

def dualEquiv (i : n) : (Idx i → R) ≃ₗ[R] DualLattice n R :=
  LinearEquiv.ofBijective (dualMap i) (by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      have mem : sectionM i x ∈ traceDual.ker := hx
      rw [ker_traceDual i,Submodule.mem_span_singleton] at mem
      obtain ⟨c,hc⟩ := mem
      have h : Congr (sectionM i x) 0 := ⟨c, by rw [zero_add,hc]⟩
      have e := (project_eq_iff i).mpr h
      rwa [map_zero,project_sectionM] at e
    · intro ℓ
      obtain ⟨X,rfl⟩ := traceDual_surjective i ℓ
      exact ⟨project i X,dual_project i X⟩)

lemma traceDual_conjugate (A : GL n R) (X : Matrix n n R) (z : principalTraceZero n R) :
    traceDual (ad A X) z = traceDual X (traceZeroConjugation A⁻¹ z) := by
  rw [traceDual_apply,traceDual_apply,ad]
  change (z.val * (A.val * X * A⁻¹.val)).trace = (A⁻¹.val * z.val * (A⁻¹)⁻¹.val * X).trace
  rw [inv_inv,Matrix.trace_mul_cycle',Matrix.mul_assoc,Matrix.mul_assoc]

lemma dual_conjugate (i : n) (A : GL n R) (x : Idx i → R) (z : principalTraceZero n R) :
    dualEquiv i ((action i A).val *ᵥ x) z = dualEquiv i x (traceZeroConjugation A⁻¹ z) := by
  change dualMap i ((action i A).val *ᵥ x) z = dualMap i x _
  rw [action_vec,dual_project,traceDual_conjugate]
  rfl

/-- Unit twists are multiplication by central scalar matrices. -/
def twist (χ : G →* Rˣ) (ρ : G →* GL n R) : G →* GL n R where
  toFun g := GeneralLinearGroup.scalar n (χ g) * ρ g
  map_one' := by rw [map_one,map_one,map_one,mul_one]
  map_mul' g h := by
    rw [map_mul,map_mul,map_mul,mul_assoc,← mul_assoc _ (ρ g),
      GeneralLinearGroup.scalar_commute (χ h) (ρ g)]
    simp only [mul_assoc]

lemma twist_vec (χ : G →* Rˣ) (ρ : G →* GL n R) (g : G) (x : n → R) :
    (twist χ ρ g).val *ᵥ x = (χ g).val • ((ρ g).val *ᵥ x) := by
  change (GeneralLinearGroup.scalar n (χ g) * ρ g).val *ᵥ x = _
  rw [Units.val_mul,GeneralLinearGroup.coe_scalar,scalar_apply,← smul_one_eq_diagonal,
    Matrix.smul_mul,Matrix.one_mul,smul_mulVec]

lemma twist_continuous [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G]
    {χ : G →* Rˣ} {ρ : G →* GL n R} (hχ : Continuous χ) (hρ : Continuous ρ) :
    Continuous (twist χ ρ) := by
  have h : Continuous (Matrix.scalar n : R → Matrix n n R) := by
    apply continuous_matrix
    intro a b
    by_cases he : a = b
    · subst b
      simp only [scalar_apply,diagonal_apply_eq]
      exact continuous_id
    · simp only [scalar_apply,diagonal_apply_ne _ he]
      exact continuous_const
  have hs : Continuous (GeneralLinearGroup.scalar n : Rˣ → GL n R) := Units.continuous_map h
  exact (hs.comp hχ).mul hρ

lemma twisted_dual (i : n) (χ : G →* Rˣ) (ρ : G →* GL n R)
    (g : G) (x : Idx i → R) (z : principalTraceZero n R) :
    dualEquiv i ((twist χ ((action i).comp ρ) g).val *ᵥ x) z =
      (χ g).val * dualEquiv i x (traceZeroConjugation (ρ g)⁻¹ z) := by
  rw [twist_vec,map_smul,LinearMap.smul_apply,MonoidHom.comp_apply,dual_conjugate]
  rfl

section Rational
variable {E : Type} [Field E] [CharZero E]

def rationalProjection (i : n) : (Idx i → E) →ₗ[E] (Idx i → E) :=
  (project i).comp ((principalTraceZero n E).subtype.comp
    (integralTraceZeroCoordinateEquiv i).symm.toLinearMap)

def rationalEquiv (i : n) : (Idx i → E) ≃ₗ[E] (Idx i → E) :=
  LinearEquiv.ofBijective (rationalProjection i) (by
    have inj : Function.Injective (rationalProjection (E := E) i) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro x hx
      let X := (integralTraceZeroCoordinateEquiv i).symm x
      have hx' : project i X.val = project i (0 : Matrix n n E) := hx.trans (map_zero _).symm
      obtain ⟨c,hc⟩ := (project_eq_iff i).mp hx'
      rw [zero_add] at hc
      have tr : X.val.trace = 0 := X.prop
      rw [hc,trace_smul,trace_one,smul_eq_mul] at tr
      let _ : Nonempty n := ⟨i⟩
      have hn : (Fintype.card n : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hz : c = 0 := (mul_eq_zero.mp tr).resolve_right hn
      have zx : X = 0 := Subtype.ext (hc.trans (by rw [hz,zero_smul]; rfl))
      apply (integralTraceZeroCoordinateEquiv i).symm.injective
      rw [map_zero]
      exact zx
    exact ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩)

lemma rational_equiv_action (i : n) (A : GL n E) (x : Idx i → E) :
    rationalEquiv i ((integralTraceZeroMatrixAction i A).val *ᵥ x) =
      (action i A).val *ᵥ rationalEquiv i x := by
  obtain ⟨X,rfl⟩ := (integralTraceZeroCoordinateEquiv i).surjective x
  have value (Y : principalTraceZero n E) :
      rationalEquiv i (integralTraceZeroCoordinateEquiv i Y) = project i Y.val := by
    change project i ((integralTraceZeroCoordinateEquiv i).symm (integralTraceZeroCoordinateEquiv i Y)).val = _
    rw [LinearEquiv.symm_apply_apply]
  rw [integralTraceZeroMatrixAction_mulVec,value,value,action_vec_project]
  rfl

end Rational
#print axioms dualEquiv
#print axioms twisted_dual
#print axioms rational_equiv_action
end NewProof.Selmer
