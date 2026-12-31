module

public import NewProof.LocalPairs

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A single split Jordan block suffices at a new dyadic determinant prime.
The complementary Frobenius need not itself be split. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing IsDiscreteValuationRing
variable {R k ι J : Type} [CommRing R] [CommRing k] [Fintype ι] [DecidableEq ι]
  [Fintype J] [DecidableEq J] {n e : ℕ}

/-- The normalized block has superdiagonal λ. -/
def normalized (x : kˣ) (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) k :=
  x.val • (1 + upperShift k (n+1))

theorem normalized_det (x : kˣ) (n : ℕ) : (normalized x n).det = x.val^(n+1) := by
  have h : (1+upperShift k (n+1)).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    rw [Matrix.add_apply,one_apply_ne hij.ne',zero_add]
    exact if_neg (by omega)
  rw [normalized,det_smul,det_of_isUpperTriangular h,Fintype.card_fin]
  simp [shift_diag]

theorem normalized_similar (x : kˣ) (n : ℕ) :
    ∃ V : GL (Fin (n+1)) k, V.val * normalized x n * V⁻¹.val =
      x.val • (1 : Matrix (Fin (n+1)) (Fin (n+1)) k) + upperShift k (n+1) := by
  let D := diagonal (fun i : Fin (n+1) => x.val^i.val)
  have hd : IsUnit D := by
    rw [isUnit_iff_isUnit_det,show D = _ from rfl,det_diagonal]
    change IsUnit (∏ i : Fin (n+1), Units.coeHom k (x^i.val))
    rw [← map_prod]
    exact Units.isUnit _
  let U := upperShift k (n+1)
  have h : x.val • (D * U) = U * D := by
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,diagonal_mul,mul_diagonal]
    by_cases hij : i.val+1 = j.val
    · rw [show U i j = 1 from if_pos hij,mul_one,one_mul,← hij,pow_succ']
    · rw [show U i j = 0 from if_neg hij,mul_zero,mul_zero,zero_mul]
  refine ⟨hd.unit,?_⟩
  change D * normalized x n * hd.unit⁻¹.val = _
  have he : D * normalized x n = (x.val • 1 + U) * D := by
    rw [normalized,Matrix.mul_smul,mul_add,mul_one,smul_add,add_mul,Matrix.smul_mul,one_mul,h]
  rw [he,mul_assoc,show D * hd.unit⁻¹.val = 1 from hd.unit.val_inv,mul_one]

variable [IsDomain R] [IsDiscreteValuationRing R] {ξ : Rˣ}

theorem reduce_two (h2 : addVal R 2 = e) (he : 0 < e) : residue R 2 = 0 := by
  rw [residue_eq_zero_iff,mem_maximalIdeal]
  intro hu
  have h := addVal_eq_zero_iff.mpr hu
  rw [h2] at h
  exact he.ne' (by exact_mod_cast h)

theorem reflection_normalized (hξ : Irreducible (ξ.val-1)) (h2 : addVal R 2 = e)
    (he : n+1 < e) (x : (ResidueField R)ˣ) (u : Rˣ) (hu : residue R u.val = x.val) :
    Pair (residue R) (normalized x n) (u.val^(n+1)) := by
  have hred : residue R ξ.val = 1 := by
    apply sub_eq_zero.mp
    rw [← map_one (residue R),← map_sub,residue_eq_zero_iff,hξ.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hex : ∃ U T : Matrix (Fin (n+1)) (Fin (n+1)) R,
      (residue R).mapMatrix U = 1 + upperShift (ResidueField R) (n+1) ∧ U.det = 1 ∧
      (residue R).mapMatrix T = 1 ∧ T*T = 1 ∧ T.det = -1 ∧ Commute U T := by
    cases n with
    | zero =>
      have h2' : (-1:ResidueField R) = 1 := by
        have h := reduce_two h2 (by omega)
        rw [map_ofNat,← one_add_one_eq_two] at h
        exact (neg_eq_of_add_eq_zero_left h)
      have hshift : upperShift (ResidueField R) 1 = 0 := by
        ext i j
        have eq : i = j := Fin.ext (by omega)
        subst i; exact shift_diag _
      refine ⟨1,-1,by rw [map_one,hshift,add_zero],det_one,?_,by simp,?_,Commute.one_left _⟩
      · rw [map_neg,map_one]
        ext i j
        have eq : i = j := Fin.ext (by omega)
        subst i; rw [Matrix.neg_apply,one_apply_eq,h2']
      · rw [Matrix.det_neg,det_one,Fintype.card_fin]; simp
    | succ n =>
      obtain ⟨_,B,_,_,_,_,_,_,hc,hr,hs,hd⟩ := integral_projector hξ h2 he
      refine ⟨dyadicBlock ξ n,1-B,block_residual _ hred n,block_det ξ n,?_,hs,hd,
        (Commute.one_right _).sub_right hc⟩
      rw [map_sub,map_one,hr,sub_zero]
  obtain ⟨U,T,hr,hd,ht,hs,he',hc⟩ := hex
  refine ⟨u.val • U,T,?_,?_,ht,hs,he',hc.smul_left _⟩
  · rw [normalized,← hu,← hr]
    exact Matrix.ext fun i j => map_mul (residue R) u.val (U i j)
  · rw [det_smul,Fintype.card_fin,hd,mul_one]

theorem frobenius_pair (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val) (hξ : Irreducible (ξ.val-1))
    (h2 : addVal R 2 = e) (he : n+1 < e) (x : (ResidueField R)ˣ)
    (B : GL J (ResidueField R)) (σ : Fin (n+1) ⊕ J ≃ ι) (C A : GL ι (ResidueField R))
    (hA : A.val = C.val * reindex σ σ (fromBlocks (normalized x n) 0 0 B.val) * C⁻¹.val) :
    ∃ F T : GL ι R, GeneralLinearGroup.map (residue R) F = A ∧
      GeneralLinearGroup.det F = t (GeneralLinearGroup.det A) ∧
      GeneralLinearGroup.map (residue R) T = 1 ∧ T*T = 1 ∧ GeneralLinearGroup.det T = -1 ∧
      Commute F T := by
  have hd : GeneralLinearGroup.det A = x^(n+1) * GeneralLinearGroup.det B := by
    apply Units.ext
    change A.val.det = _
    rw [hA,det_mul,det_mul,mul_right_comm,← det_mul,show C.val*C⁻¹.val = 1 from C.val_inv,
      det_one,one_mul,det_reindex_self,det_fromBlocks_zero₂₁,normalized_det,
      Units.val_mul,Units.val_pow_eq_pow_val]
    rfl
  obtain ⟨Y,hy,hy'⟩ := teich_lift t ht B
  obtain ⟨V,hv⟩ := lift_matrix C
  have h := (((reflection_normalized hξ h2 he x (t x) (ht x)).add_block Y).reindex σ).conjugate V
  have hy₁ : (residue R).mapMatrix Y.val = B.val := congrArg Units.val hy
  have hy₂ : Y.val.det = (t (GeneralLinearGroup.det B)).val := congrArg Units.val hy'
  rw [hy₁,hy₂,hv,← hA] at h
  apply Pair.units
  rw [hd,map_mul,map_pow,Units.val_mul,Units.val_pow_eq_pow_val]
  exact h

end NewProof.Local
