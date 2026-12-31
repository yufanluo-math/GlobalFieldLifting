module

public import NewProof.GradedRoots
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The two local models at arbitrary height. Their determinant formulas
are valid over every commutative coefficient ring. -/
noncomputable section
namespace NewProof.Trunc
open Matrix NewProof.Graded
variable {R k ι : Type} [CommRing R] [Field k] [Fintype ι] [DecidableEq ι]
  {N : Matrix ι ι k} {x : R}


theorem det_rank_one (u v : ι → R) :
    (1 + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  let A : Matrix ι (Fin 1) R := Matrix.of fun i _ => u i
  let B : Matrix (Fin 1) ι R := Matrix.of fun _ j => v j
  have e : A * B = vecMulVec u v := by
    ext i j
    simp [A,B,Matrix.mul_apply,vecMulVec_apply]
  rw [← e,det_one_add_mul_comm,det_fin_one,Matrix.add_apply,one_apply_eq]
  rfl

omit [Fintype ι] in
theorem rank_one_single (i l : ι) (a : R) :
    (single i l a : Matrix ι ι R) = vecMulVec (Pi.single i a) (Pi.single l 1) := by
  ext s t
  by_cases hs : i = s <;> by_cases ht : l = t <;>
    simp [vecMulVec_apply,Matrix.single,hs,ht,eq_comm]

omit [Fintype ι] in
theorem rank_one_root (hN : N ∈ roots ι k) :
    ∃ u v : ι → k, N = vecMulVec u v := by
  obtain ⟨i,l,a,_,_,rfl|rfl⟩ := hN
  · exact ⟨_,_,rank_one_single i l a⟩
  · exact ⟨_,_,rfl⟩

theorem det_line (x : R) (t : k →+* R) (hN : N ∈ roots ι k) :
    (1 + x • t.mapMatrix N).det = 1 := by
  have h : (x • t.mapMatrix N).trace = 0 := by
    rw [trace_smul,RingHom.mapMatrix_apply,← AddMonoidHom.map_trace,
      (roots_good hN).1,map_zero,smul_zero]
  obtain ⟨u,v,rfl⟩ := rank_one_root hN
  have e : t.mapMatrix (vecMulVec u v) = vecMulVec (t ∘ u) (t ∘ v) := by
    ext i l
    exact map_mul t (u i) (v l)
  rw [e,← smul_vecMulVec,trace_vecMulVec,dotProduct_comm] at h
  rw [e,← smul_vecMulVec,det_rank_one,h,add_zero]

def line (x : R) (t : k →+* R) (N : ↥(roots ι k)) : GL ι R :=
  ((isUnit_iff_isUnit_det _).mpr (show IsUnit (1+x • t.mapMatrix N.val).det by
    rw [det_line x t N.property]; exact isUnit_one)).unit

@[simp] theorem line_val (x : R) (t : k →+* R) (N : ↥(roots ι k)) :
    (line x t N).val = 1 + x • t.mapMatrix N.val := rfl

@[simp] theorem line_det (x : R) (t : k →+* R) (N : ↥(roots ι k)) :
    GeneralLinearGroup.det (line x t N) = 1 := Units.ext (det_line x t N.property)

theorem line_add (x y : R) (t : k →+* R) (N : ↥(roots ι k)) :
    line (x+y) t N = line x t N * line y t N := by
  apply Units.ext
  rw [Units.val_mul,line_val,line_val,line_val,add_smul,add_mul,one_mul,mul_add,
    mul_one,smul_mul_assoc,mul_smul_comm,← map_mul,(roots_good N.property).2.2,
    map_zero,smul_zero,smul_zero]
  abel

@[simp] theorem line_zero (t : k →+* R) (N : ↥(roots ι k)) :
    line 0 t N = 1 := by
  apply Units.ext
  rw [line_val,zero_smul,add_zero,Units.val_one]

theorem line_pow (x : R) (t : k →+* R) (N : ↥(roots ι k)) (m : ℕ) :
    (line x t N)^m = line (m • x) t N := by
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,succ_nsmul,line_add]

theorem det_pivot (x : R) (i : ι) :
    (1 + single i i x : Matrix ι ι R).det = 1+x := by
  rw [rank_one_single,det_rank_one]
  simp

def pivot (i : ι) (d : Rˣ) : GL ι R :=
  ((isUnit_iff_isUnit_det _).mpr (show IsUnit (1 + single i i (d.val-1) : Matrix ι ι R).det by
    rw [det_pivot,add_sub_cancel]; exact d.isUnit)).unit

@[simp] theorem pivot_val (i : ι) (d : Rˣ) :
    (pivot i d).val = 1 + single i i (d.val-1) := rfl

@[simp] theorem pivot_det (i : ι) (d : Rˣ) :
    GeneralLinearGroup.det (pivot i d) = d := by
  apply Units.ext
  change (1 + single i i (d.val-1) : Matrix ι ι R).det = _
  rw [det_pivot,add_sub_cancel]

@[simp] theorem pivot_one (i : ι) : pivot i (1:Rˣ) = 1 := by
  apply Units.ext
  simp

theorem pivot_mul (i : ι) (d e : Rˣ) : pivot i (d*e) = pivot i d * pivot i e := by
  apply Units.ext
  rw [Units.val_mul,pivot_val,pivot_val,pivot_val,add_mul,one_mul,mul_add, mul_one,
    single_mul_single_same,Units.val_mul]
  rw [add_assoc,← single_add,← single_add]
  congr 2
  ring

#print axioms line_det
#print axioms pivot_mul
end NewProof.Trunc
end
