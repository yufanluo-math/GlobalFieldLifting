module

public import NewProof.LocalProjector

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Transfer a dyadic unramified lift and its commuting quadratic reflection
through a direct sum, reindexing and change of integral frame. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing
variable {R k ι J : Type} [CommRing R] [CommRing k]
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  {q : R →+* k} {A : Matrix ι ι k} {d : R}

def Pair (q : R →+* k) (A : Matrix ι ι k) (d : R) : Prop :=
  ∃ F T : Matrix ι ι R, q.mapMatrix F = A ∧ F.det = d ∧
    q.mapMatrix T = 1 ∧ T*T = 1 ∧ T.det = -1 ∧ Commute F T

theorem Pair.units {A : GL ι k} {d : Rˣ} (h : Pair q A.val d.val) :
    ∃ F T : GL ι R, GeneralLinearGroup.map q F = A ∧ GeneralLinearGroup.det F = d ∧
      GeneralLinearGroup.map q T = 1 ∧ T*T = 1 ∧ GeneralLinearGroup.det T = -1 ∧
      Commute F T := by
  obtain ⟨F,T,hF,hd,hT,ht,he,hc⟩ := h
  have hu : IsUnit F := (isUnit_iff_isUnit_det _).mpr (hd.symm ▸ d.isUnit)
  let U : GL ι R := ⟨T,T,ht,ht⟩
  exact ⟨hu.unit,U,Units.ext hF,Units.ext hd,Units.ext hT,Units.ext ht,
    Units.ext he,Units.ext hc.eq⟩

theorem red_blocks (q : R →+* k) (F : Matrix ι ι R) (G : Matrix J J R) :
    q.mapMatrix (fromBlocks F 0 0 G) =
      fromBlocks (q.mapMatrix F) 0 0 (q.mapMatrix G) := by
  rw [RingHom.mapMatrix_apply,Matrix.fromBlocks_map]
  simp only [Matrix.map_zero _ (map_zero q),RingHom.mapMatrix_apply]

theorem Pair.add_block (h : Pair q A d) (G : Matrix J J R) :
    Pair q (fromBlocks A 0 0 (q.mapMatrix G)) (d*G.det) := by
  obtain ⟨F,T,hF,hd,hT,ht,he,hc⟩ := h
  refine ⟨fromBlocks F 0 0 G,fromBlocks T 0 0 1,?_,?_,?_,?_,?_,?_⟩
  · rw [red_blocks,hF]
  · rw [det_fromBlocks_zero₂₁,hd]
  · rw [red_blocks,hT,map_one,fromBlocks_one]
  · simp [fromBlocks_multiply,ht]
  · rw [det_fromBlocks_zero₂₁,he,det_one,mul_one]
  · show _ * _ = _ * _
    simp [fromBlocks_multiply,hc.eq]

theorem Pair.reindex (h : Pair q A d) (e : ι ≃ J) :
    Pair q (Matrix.reindex e e A) d := by
  obtain ⟨F,T,hF,hd,hT,ht,he,hc⟩ := h
  let f := reindexRingEquiv R e
  have red (Y : Matrix ι ι R) :
      q.mapMatrix (f Y) = reindexRingEquiv k e (q.mapMatrix Y) := rfl
  refine ⟨f F,f T,?_,(det_reindex_self e F).trans hd,?_,?_,
    (det_reindex_self e T).trans he,hc.map f⟩
  · rw [red,hF]; rfl
  · rw [red,hT,map_one]
  · rw [← map_mul,ht,map_one]

theorem Pair.conjugate (h : Pair q A d) (V : GL ι R) :
    Pair q ((GeneralLinearGroup.map q V).val * A * (GeneralLinearGroup.map q V)⁻¹.val) d := by
  obtain ⟨F,T,hF,hd,hT,ht,he,hc⟩ := h
  have hv : V.val * V⁻¹.val = 1 := V.val_inv
  have hw : V⁻¹.val * V.val = 1 := V.inv_val
  have det (Y : Matrix ι ι R) : (V.val*Y*V⁻¹.val).det = Y.det := by
    rw [det_mul,det_mul,mul_right_comm,← det_mul,hv,det_one,one_mul]
  have mul (Y Z : Matrix ι ι R) :
      V.val*Y*V⁻¹.val*(V.val*Z*V⁻¹.val) = V.val*(Y*Z)*V⁻¹.val := by
    simp only [mul_assoc,← mul_assoc V⁻¹.val V.val,hw,one_mul]
  refine ⟨V.val*F*V⁻¹.val,V.val*T*V⁻¹.val,?_,(det F).trans hd,?_,?_,(det T).trans he,?_⟩
  · rw [map_mul,map_mul,hF,← map_inv]; rfl
  · rw [map_mul,map_mul,hT,mul_one,← map_mul,hv,map_one]
  · rw [mul,ht,mul_one,hv]
  · show _ * _ = _ * _
    rw [mul,mul,hc.eq]

section Lift
variable [IsLocalRing R]

theorem lift_matrix (A : GL ι (ResidueField R)) :
    ∃ V : GL ι R, GeneralLinearGroup.map (residue R) V = A := by
  choose x hx using fun i j => residue_surjective (A.val i j)
  let Y := Matrix.of x
  have hy : (residue R).mapMatrix Y = A.val := Matrix.ext hx
  have hu : IsUnit Y := by
    rw [isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,RingHom.map_det,hy]
    exact (GeneralLinearGroup.det A).ne_zero
  exact ⟨hu.unit,Units.ext hy⟩

/-- Rescale one row to prescribe the exact determinant. -/
theorem lift_matrix_det (i₀ : ι) (A : GL ι (ResidueField R))
    (u : Rˣ) (hu : residue R u.val = (GeneralLinearGroup.det A).val) :
    ∃ V : GL ι R, GeneralLinearGroup.map (residue R) V = A ∧ GeneralLinearGroup.det V = u := by
  obtain ⟨Y,hY⟩ := lift_matrix A
  let c := u * (GeneralLinearGroup.det Y)⁻¹
  have hc : residue R c.val = 1 := by
    have h : Units.map (residue R).toMonoidHom u = GeneralLinearGroup.det A := Units.ext hu
    have he : Units.map (residue R).toMonoidHom c = 1 := by
      dsimp only [c]
      have hdet : Units.map (residue R).toMonoidHom (GeneralLinearGroup.det Y) =
          GeneralLinearGroup.det A := (GeneralLinearGroup.map_det (residue R) Y).symm.trans
            (congrArg GeneralLinearGroup.det hY)
      rw [map_mul,map_inv,h,hdet,mul_inv_cancel]
    exact congrArg Units.val he
  let F := Y.val.updateRow i₀ (c.val • Y.val i₀)
  have hd : F.det = u.val := by
    dsimp only [F]
    rw [det_updateRow_smul,updateRow_eq_self]
    exact congrArg Units.val (show c*GeneralLinearGroup.det Y = u from inv_mul_cancel_right _ _)
  have hv : IsUnit F := (isUnit_iff_isUnit_det F).mpr (hd.symm ▸ u.isUnit)
  refine ⟨hv.unit,?_,Units.ext hd⟩
  rw [← hY]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change residue R (F i j) = residue R (Y.val i j)
  dsimp only [F]
  by_cases hi : i = i₀
  · subst i; rw [updateRow_self,Pi.smul_apply,smul_eq_mul,map_mul,hc,one_mul]
  · rw [updateRow_ne hi]

/-- Also works when the complementary block has size zero. -/
theorem teich_lift (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val) (A : GL ι (ResidueField R)) :
    ∃ V : GL ι R, GeneralLinearGroup.map (residue R) V = A ∧
      GeneralLinearGroup.det V = t (GeneralLinearGroup.det A) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have hd : GeneralLinearGroup.det A = 1 := Units.ext det_isEmpty
    refine ⟨1,Subsingleton.elim _ _,?_⟩
    rw [hd,map_one,map_one]
  | inr h => exact lift_matrix_det h.some A _ (ht _)

end Lift
end NewProof.Local
