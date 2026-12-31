module

public import NewProof.TruncMonomial
public import NewProof.RootMatrix
public import NewProof.MixedHeights

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Matrix operations in the truncated rings. The single lift rule
reduces to the requested matrix, keeps the determinant, and takes
a constant input with constant determinant to the same constant. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded
variable {D I k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {p j h r m : ℕ}


abbrev redGL (le : j ≤ h) : GL ι (Alg D k h) →* GL ι (Alg D k j) :=
  GeneralLinearGroup.map (reduce le)
abbrev resGL (hh : 1 ≤ h) : GL ι (Alg D k h) →* GL ι k :=
  GeneralLinearGroup.map (residue hh)
abbrev conGL (D : Type) (h : ℕ) : GL ι k →* GL ι (Alg D k h) :=
  GeneralLinearGroup.map (scalar h)

@[simp] theorem res_con (hh : 1 ≤ h) (A : GL ι k) : resGL hh (conGL D h A) = A := by
  apply Units.ext
  exact Matrix.ext fun _ _ => res_scalar hh _

@[simp] theorem red_con (le : j ≤ h) (A : GL ι k) :
    redGL le (conGL D h A) = conGL D j A := rfl

theorem red_res (hj : 1 ≤ j) (le : j ≤ h) (A : GL ι (Alg D k h)) :
    resGL hj (redGL le A) = resGL (hj.trans le) A := by
  apply Units.ext
  apply Matrix.ext
  intro i l
  change residue hj (reduce le (A.val i l)) = residue (hj.trans le) (A.val i l)
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (A.val i l)
  rw [← hx]
  rfl

theorem red_red (lm : j ≤ m) (le : m ≤ h) (A : GL ι (Alg D k h)) :
    redGL lm (redGL le A) = redGL (lm.trans le) A := Mixed.red_chain _ _ _ _

@[simp] theorem red_self (A : GL ι (Alg D k h)) : redGL le_rfl A = A := by
  apply Units.ext
  apply Matrix.ext
  intro i l
  change reduce le_rfl (A.val i l) = A.val i l
  obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective (A.val i l)
  rw [← hx]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem unit_of_residue (hh : 1 ≤ h) {x : Alg D k h} (hx : residue hh x ≠ 0) : IsUnit x := by
  let y := scalar (D := D) h (residue hh x)⁻¹
  let z := 1-x*y
  have hz : z ∈ aug D k h := by
    rw [← residue_ker hh,RingHom.mem_ker]
    unfold z y
    rw [map_sub,map_one,map_mul,res_scalar,mul_inv_cancel₀ hx,sub_self]
  have e := mul_neg_geom_sum z h
  rw [high_zero (Ideal.pow_mem_pow hz h) le_rfl,sub_zero,
    show 1 - z = x*y by unfold z; abel] at e
  exact isUnit_of_mul_isUnit_left (IsUnit.of_mul_eq_one _ e)

theorem surj_GL (hj : 1 ≤ j) (le : j ≤ h) :
    Function.Surjective (redGL (D := D) (ι := ι) (k := k) le) := by
  intro A
  choose f hf using (show Function.Surjective (reduce (D := D) (k := k) le) from
    Ideal.Quotient.factor_surjective _)
  let B := A.val.map f
  have e : (reduce le).mapMatrix B = A.val := Matrix.ext fun _ _ => hf _
  have eu : IsUnit B.det := by
    apply unit_of_residue (hj.trans le)
    have r : residue (hj.trans le) B.det = residue hj (reduce le B.det) := by
      obtain ⟨x,hx⟩ := Ideal.Quotient.mk_surjective B.det
      rw [← hx]; rfl
    rw [r,RingHom.map_det,e]
    have ok := (GeneralLinearGroup.det (resGL hj A)).ne_zero
    rw [resGL,GeneralLinearGroup.map_det] at ok
    exact ok
  exact ⟨((isUnit_iff_isUnit_det _).mpr eu).unit,Units.ext e⟩

theorem lift_rule (i₀ : ι) (hj : 1 ≤ j) (le : j ≤ h) :
    ∃ f : GL ι (Alg D k j) → (Alg D k h)ˣ → GL ι (Alg D k h),
      (∀ A d, GeneralLinearGroup.det A = Units.map (reduce le).toMonoidHom d →
        redGL le (f A d) = A ∧ GeneralLinearGroup.det (f A d) = d) ∧
      (∀ B : GL ι k, f (conGL D j B) (GeneralLinearGroup.det (conGL D h B)) = conGL D h B) := by
  classical
  choose v hv using (surj_GL (D := D) (ι := ι) (k := k) hj le)
  let u (A : GL ι (Alg D k j)) :=
    if conGL D j (resGL hj A) = A then conGL D h (resGL hj A) else v A
  have hu (A) : redGL le (u A) = A := by
    unfold u
    split
    · exact (red_con le _).trans ‹_›
    · exact hv _
  have cp (d : (Alg D k h)ˣ) :
      redGL (ι := ι) le (pivot i₀ d) = pivot i₀ (Units.map (reduce le).toMonoidHom d) := by
    apply Units.ext
    change (reduce le).mapMatrix (pivot i₀ d).val = _
    rw [pivot_val,pivot_val,map_add,map_one,RingHom.mapMatrix_apply,Matrix.map_single,
      map_sub,map_one]
    rfl
  refine ⟨fun A d => pivot i₀ (d / GeneralLinearGroup.det (u A)) * u A,?_,?_⟩
  · intro A d e
    constructor
    · have ea : Units.map (reduce le).toMonoidHom (GeneralLinearGroup.det (u A)) =
          GeneralLinearGroup.det A := (GeneralLinearGroup.map_det _ _).symm.trans (congrArg _ (hu A))
      rw [map_mul,cp,map_div,ea,← e,div_self',pivot_one,one_mul,hu]
    · rw [map_mul,pivot_det,div_mul_cancel]
  · intro B
    have eq : u (conGL D j B) = conGL D h B := by
      unfold u
      rw [res_con hj,if_pos rfl]
    dsimp only
    rw [eq,div_self',pivot_one,one_mul]

#print axioms surj_GL
#print axioms lift_rule
end NewProof.Trunc
end
