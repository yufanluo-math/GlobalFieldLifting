module

public import NewProof.TemporaryOrbit
public import NewProof.InertiaPairs
public import NewProof.MixedNorm

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The finite list of temporary frames and the signed inertia equations
-/
noncomputable section
namespace NewProof.Temporary
open Matrix Graded LiftingAudit Diagonal Inertia
variable {R ι Λ : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    {I : Ideal R} {π : R} {p a w : ℕ} {i j : ι}

theorem frame_value (hij : i ≠ j) (U : GL ι R) (y : R) :
    (Mixed.frame U (SpecialLinearGroup.transvection hij y)).val =
      1 + y • ad U (single i j 1) := by
  change U.val * (SpecialLinearGroup.transvection hij y).val * U⁻¹.val = _
  rw [SpecialLinearGroup.transvection_coe,← show y • single i j (1:R) = single i j y by
    rw [smul_single,smul_eq_mul,mul_one],mul_add,mul_one,add_mul,
    ← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_smul,Matrix.smul_mul]
  rfl

theorem vector_exp [IsDomain R] (hI : I = principalAdicIdeal π) (hπ : π ≠ 0)
    (hw : w ≤ a) (hij : i ≠ j) (U : GL ι R) :
    (matrixKernel ι hI hπ hw).inc (vector I w hij U) =
      GeneralLinearGroup.map (proj I (a+w))
        (Mixed.frame U (SpecialLinearGroup.transvection hij (π^a))) := by
  subst I
  let A := ad U (single i j 1)
  let H := principalAdicIdeal π
  apply Units.ext
  change 1 + principalMatrixShift π a w ((proj H w).mapMatrix A) =
    (proj H (a+w)).mapMatrix (Mixed.frame U (SpecialLinearGroup.transvection hij (π^a))).val
  rw [frame_value,map_add,map_one]
  congr 1

theorem vector_neg [IsDomain R] (hI : I = principalAdicIdeal π) (hπ : π ≠ 0)
    (hw : w ≤ a) (hij : i ≠ j) (U : GL ι R) :
    (matrixKernel ι hI hπ hw).inc (-vector I w hij U) =
      GeneralLinearGroup.map (proj I (a+w))
        (Mixed.frame U (SpecialLinearGroup.transvection hij (-(π^a)))) := by
  rw [Moving.Kernel.neg,vector_exp,← map_inv,Mixed.frame,Mixed.frame,
    ← SpecialLinearGroup.transvection_inv,map_inv SpecialLinearGroup.toGL]
  congr 1
  group

theorem signed_vector [IsDomain R] (hI : I = principalAdicIdeal π) (hπ : π ≠ 0)
    (hw : w ≤ a) (hij : i ≠ j) (Y : Λ → GL ι R) (l : Λ ⊕ Λ) :
    ∃ y : R, (y = π^(a+0) ∨ y = -(π^(a+0))) ∧
      (matrixKernel ι hI hπ hw).inc (signed (fun i => vector I w hij (Y i)) l) =
        GeneralLinearGroup.map (proj I (a+w))
          (Mixed.frame (both Y l) (SpecialLinearGroup.transvection hij y)) := by
  cases l with
  | inl x => exact ⟨π^a,Or.inl rfl,vector_exp hI hπ hw hij (Y x)⟩
  | inr x => exact ⟨-(π^a),Or.inr rfl,vector_neg hI hπ hw hij (Y x)⟩

theorem finite_vectors [IsLocalRing R] [Finite (trunc I w)] (p : ℕ)
    [Module (ZMod p) (T ι I w)] (hij : i ≠ j) :
    ∃ (Λ : Type) (_ : Fintype Λ) (Y : Λ → GL ι R),
      Submodule.span (ZMod p) (Set.range (fun l => vector I w hij (Y l))) = ⊤ := by
  classical
  let A := Set.range (vector I w hij)
  let Y := fun x : A => x.property.choose
  have e : Set.range (fun l => vector I w hij (Y l)) = A := by
    apply Set.Subset.antisymm
    · rintro _ ⟨l,rfl⟩
      exact ⟨Y l,rfl⟩
    · intro x hx
      exact ⟨⟨x,hx⟩,hx.choose_spec⟩
  exact ⟨A,Fintype.ofFinite _,Y,by rw [e]; exact span_vector p hij⟩

#print axioms finite_vectors
#print axioms signed_vector
end NewProof.Temporary
end
