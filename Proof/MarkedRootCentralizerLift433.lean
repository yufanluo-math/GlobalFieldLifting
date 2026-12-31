module

public import MarkedRootCentralizerCoordinates433
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section


/-! Determinant-one centralizer lifts of every prescribed finite width.
The two-coordinate case uses the original root line integrally. -/
noncomputable section
namespace LiftingAudit.MarkedRoot
open Matrix
set_option Elab.async false
set_option maxHeartbeats 1000000
variable {O R I : Type*} [CommRing O] [CommRing R] [Fintype I] [DecidableEq I]

theorem map_smul (r : O →+* R) (s : O) (A : Matrix I I O) :
    r.mapMatrix (s • A)= r s • r.mapMatrix A := by
  ext i j
  exact r.map_mul s (A i j)

omit [Fintype I] in
theorem root_parameter (i j : I) (s : O) : s • root O i j=Matrix.single i j s := by
  ext a b
  change s*(if i=a ∧ j=b then 1 else 0)=if i=a ∧ j=b then s else 0
  split <;> simp

theorem line_lift (π : O) (d l : ℕ) (hl : l≤d) (i j : I) (hij : i≠j)
    (c : PrincipalAdicQuotient π l) :
    ∃ (Z : GL I O) (b : O), GeneralLinearGroup.det Z=1 ∧ Commute Z.val (root O i j) ∧
      Z.val=1+(π^d*b) • root O i j ∧
      GeneralLinearGroup.map (principalAdicMk π (d+l)) Z =
        principalMatrixExp π d l hl (Multiplicative.ofAdd (c • root _ i j)) := by
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective c
  let A : Matrix I I O := 1+(π^d*b) • root O i j
  have detA : A.det=1 := by
    change (1+(π^d*b) • root O i j).det=1
    rw [root_parameter]
    exact Matrix.det_transvection_of_ne i j hij _
  let Z := GeneralLinearGroup.mk'' A (detA ▸ isUnit_one)
  refine ⟨Z,b,Units.ext detA,(Commute.one_left _).add_left ((Commute.refl _).smul_left _),rfl,Units.ext ?_⟩
  change (principalAdicMk π (d+l)).mapMatrix (1+(π^d*b) • root O i j) = _
  rw [←smul_smul,increment_reduction π d l hl,map_smul,map_root,show principalAdicMk π l b=c from hb]

theorem two_coordinate_line (i j : I) (hij : i≠j) (hall : ∀ a, a=i ∨ a=j) (h2 : IsUnit (2 : R))
    (C : Matrix I I R) (htr : C.trace=0) (hcom : Commute C (root R i j)) :
    C=C i j • root R i j := by
  obtain ⟨_,hr,hd⟩ := (centralizer_iff C i j).mp hcom
  have huniv : (Finset.univ : Finset I)={i,j} := by ext a; simpa only [Finset.mem_univ,
    true_iff,Finset.mem_insert,Finset.mem_singleton] using hall a
  have hz : (2:R)*C i i=0 := by
    simpa only [Matrix.trace,huniv,Finset.sum_insert (by simpa using hij : i∉({j} : Finset I)),
      Finset.sum_singleton,Matrix.diag_apply,←hd,two_mul] using htr
  have hi : C i i=0 := h2.mul_right_inj.mp (hz.trans (mul_zero _).symm)
  have hji : C j i=0 := hr i hij
  rw [root_parameter]
  ext a b
  rcases hall a with ha | ha <;> rcases hall b with hb | hb <;>
    rw [ha,hb] <;> simp [Matrix.single,hij,hij.symm,hi,←hd,hji]

variable [IsLocalRing O]
theorem isolated_lift (π : O) (hπ : π∈IsLocalRing.maximalIdeal O)
    (d l : ℕ) (hl : l≤d) (hd : 0<d) (i j k : I) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (C : Matrix I I (PrincipalAdicQuotient π l)) (htr : C.trace=0) (hcom : Commute C (root _ i j)) :
    ∃ Z : GL I O, GeneralLinearGroup.det Z=1 ∧ Commute Z.val (root O i j) ∧
      GeneralLinearGroup.map (principalAdicMk π (d+l)) Z=principalMatrixExp π d l hl (Multiplicative.ofAdd C) := by
  obtain ⟨L,hL,hLC⟩ := lift_commuting (principalAdicMk π l) Ideal.Quotient.mk_surjective i j hij C hcom
  let A : Matrix I I O := 1+π^d • L
  let q := principalAdicMk π (d+l)
  let r := IsLocalRing.residue O
  have hr : r π=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hπ
  have hA : r.mapMatrix A=1 := by
    change r.mapMatrix (1+π^d • L)=1
    rw [map_add,map_one,map_smul,map_pow,hr,zero_pow hd.ne',zero_smul,add_zero]
  have unitA : IsUnit A.det := by
    apply isUnit_of_map_unit r
    rw [RingHom.map_det,hA,Matrix.det_one]
    exact isUnit_one
  let u := unitA.unit
  have hu : (u : O)=A.det := unitA.unit_spec
  have hred : q.mapMatrix A = (principalMatrixExp π d l hl (Multiplicative.ofAdd C)).val :=
    (increment_reduction π d l hl L).trans (by rw [hL])
  have hdq : q (u : O)=1 := by
    rw [hu,RingHom.map_det,hred]
    change (1+principalMatrixShift π d l C).det=1
    rw [principalMatrixShift_det_one_add π d l hl,htr,map_zero,add_zero]
  have hdi : q (↑u⁻¹ : O)=1 := by
    have h := congrArg q (Units.inv_mul u)
    simpa only [map_mul,hdq,mul_one,map_one] using h
  let D : Matrix I I O := diagonal (fun a => if k=a then (↑u⁻¹ : O) else 1)
  have hD : D.det=(↑u⁻¹ : O) := by simp [D,Matrix.det_diagonal,Finset.prod_ite_eq]
  have hDA : (D*A).det=1 := by rw [Matrix.det_mul,hD,←hu,Units.inv_mul]
  let Z := GeneralLinearGroup.mk'' (D*A) (hDA ▸ isUnit_one)
  have hDq : q.mapMatrix D=1 := by
    ext a b
    by_cases hab : a=b
    · subst b
      by_cases hka : k=a <;> simp [D,hka,RingHom.mapMatrix_apply,hdi]
    · simp [D,hab,RingHom.mapMatrix_apply]
  have hDC : Commute D (root O i j) := by
    apply (centralizer_iff D i j).mpr
    exact ⟨fun a ha => by simp [D,Matrix.diagonal,ha],fun b hb => by simp [D,Matrix.diagonal,hb.symm],
      by simp [D,hik.symm,hjk.symm]⟩
  refine ⟨Z,Units.ext hDA,hDC.mul_left ((Commute.one_left _).add_left (hLC.smul_left _)),Units.ext ?_⟩
  change q.mapMatrix (D*A)=_
  rw [map_mul,hDq,one_mul,hred]

#print axioms line_lift
#print axioms two_coordinate_line
#print axioms isolated_lift
end LiftingAudit.MarkedRoot
