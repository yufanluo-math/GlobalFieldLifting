module

public import NewProof.GradedRegularLow
public import NewProof.GradedRegularMatrix
public import NewProof.TruncTorus

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A square root of the norm, and determinant-one Frobenius
matrices reducing to the identity in the initial window. The
2-adic unit is chosen on the branch congruent to one modulo four. -/
noncomputable section
namespace NewProof.Bootstrap
open Matrix NewProof.Graded NewProof.Trunc Finset
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  {I : Ideal R} {h p q r : ℕ} [Fact p.Prime]

theorem norm_root (f : ℤ_[p] →+* R) (hp : (p:R) ∈ I^h)
    (hr : 3 ≤ r) (hq : ∃ n, q = 1 + p^r*n) :
    ∃ a : Rˣ, a.val^2 = (q:R) ∧ umap (proj I h) a = 1 := by
  have hd : ((p:ℤ_[p])^3) ∣ (q:ℤ_[p]) - 1 := by
    obtain ⟨n,eq⟩ := hq
    rw [eq,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _
  obtain ⟨x,hx,u,e,_⟩ := padic_square_root_branch hd
  have d : (p:ℤ_[p]) ∣ x-1 := by
    split at e
    · subst p
      exact dvd_trans (show (2:ℤ_[2]) ∣ 4 by exact ⟨2,by ring⟩) e
    · exact e
  have m : f x - 1 ∈ I^h := by
    obtain ⟨y,hy⟩ := d
    rw [← map_one f,← map_sub,hy,map_mul,map_natCast]
    exact (I^h).mul_mem_right _ hp
  refine ⟨umap f u.unit,?_,Units.ext ?_⟩
  · change f x ^ 2 = (q:R)
    rw [← map_pow,hx,map_natCast]
  · change proj I h (f x) = 1
    rw [← map_one (proj I h)]
    exact Ideal.Quotient.eq.mpr m

def weights (i j : ι) (a : Rˣ) : ι → Rˣ :=
  Pi.mulSingle i a * Pi.mulSingle j (a⁻¹)

theorem balanced (i j : ι) (a : Rˣ) : (∏ l, weights i j a l) = 1 := by
  simp only [weights,Pi.mul_apply,prod_mul_distrib,Pi.mulSingle_apply]
  rw [Fintype.prod_ite_eq' i (fun _ => a),Fintype.prod_ite_eq' j (fun _ => a⁻¹),mul_inv_cancel]

def scale (i j : ι) (a : Rˣ) : GL ι R :=
  SpecialLinearGroup.toGL (diagonalSL (weights i j a) (balanced _ _ _))

theorem scale_det (i j : ι) (a : Rˣ) : GeneralLinearGroup.det (scale i j a) = 1 :=
  Units.ext (diagonalSL _ (balanced i j a)).property

theorem scale_trivial (i j : ι) {a : Rˣ} (ha : umap (proj I h) a = 1) :
    GeneralLinearGroup.map (proj I h) (scale i j a) = 1 := by
  have e (l : ι) : umap (proj I h) (weights i j a l) = 1 := by
    simp [weights,Pi.mulSingle_apply,apply_ite (umap (proj I h)),ha]
  apply Units.ext
  ext l s
  rw [GeneralLinearGroup.map_apply]
  change proj I h (diagonal (fun z => (weights i j a z).val) l s) = (1 : Matrix ι ι _) l s
  by_cases hl : l = s
  · subst s
    rw [diagonal_apply_eq,one_apply_eq]
    exact congrArg Units.val (e l)
  · rw [diagonal_apply_ne _ hl,one_apply_ne hl,map_zero]

abbrev rootGL {i j : ι} (hij : i ≠ j) (y : R) :=
  SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij y)

theorem root_relation {i j : ι} (hij : i ≠ j) {a : Rˣ} (ha : a.val^2 = (q:R)) (y : R) :
    scale i j a * rootGL hij y * (scale i j a)⁻¹ = (rootGL hij y)^q := by
  apply tame_diagonal
  simp only [weights,Pi.mul_apply,Pi.mulSingle_eq_same,Pi.mulSingle_eq_of_ne hij,
    Pi.mulSingle_eq_of_ne hij.symm,mul_one,one_mul,← ha,pow_two,mul_assoc,Units.mul_inv,mul_one]

#print axioms norm_root
#print axioms root_relation
end NewProof.Bootstrap
end
