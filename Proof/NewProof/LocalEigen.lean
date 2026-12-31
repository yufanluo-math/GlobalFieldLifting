module

public import NewProof.LocalAt
public import NewProof.LocalNewPrime
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! One residue extension can be chosen before the sign character is
known. It contains an eigenpair for each matrix of the whole finite
residual group and a solution of z²+z=1 for the dyadic norm step. -/
noncomputable section
namespace NewProof.Local
open Polynomial Matrix LiftingCharZero.CHT
variable {k K ι : Type} [Field k] [Field K] [Fintype ι] [DecidableEq ι]

def SplitMatrices (ι : Type) [Fintype ι] [DecidableEq ι] (f : k →+* K) : Prop :=
  ∀ A : GL ι k, ∃ (x : Kˣ) (v : ι → K), v ≠ 0 ∧
    (GeneralLinearGroup.map f A).val *ᵥ v = x.val • v

theorem SplitMatrices.extend {L : Type} [Field L] {f : k →+* K}
    (h : SplitMatrices ι f) (j : K →+* L) : SplitMatrices ι (j.comp f) := by
  intro A
  obtain ⟨x,v,hv,he⟩ := h A
  refine ⟨Units.map j.toMonoidHom x,j ∘ v,?_,?_⟩
  · intro hz
    exact hv (funext fun i => j.injective ((congrFun hz i).trans (map_zero j).symm))
  · funext i
    have h := j.map_mulVec (GeneralLinearGroup.map f A).val v i
    rw [he,Pi.smul_apply,smul_eq_mul,map_mul] at h
    exact h.symm

theorem quadratic_root [IsAlgClosed K] : ∃ z : K, z^2+z = 1 := by
  let f : K[X] := X^2+(X-1)
  have hd : f.degree ≠ 0 := by
    have h : (X-1 : K[X]).degree < (X^2 : K[X]).degree :=
      lt_of_le_of_lt (degree_sub_le _ _) (max_lt_iff.mpr ⟨by simp,by simp⟩)
    rw [show f.degree = (X^2 : K[X]).degree from degree_add_eq_left_of_degree_lt h]
    simp
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root f hd
  refine ⟨z,sub_eq_zero.mp ?_⟩
  simpa [IsRoot,f,← add_sub_assoc] using hz

theorem eigenpair [Nonempty ι] [IsAlgClosed K] (A : GL ι K) :
    ∃ (x : K) (v : ι → K), x ≠ 0 ∧ v ≠ 0 ∧ A.val *ᵥ v = x • v := by
  obtain ⟨x,hx⟩ := Module.End.exists_eigenvalue A.val.mulVecLin
  obtain ⟨v,hv⟩ := hx.exists_hasEigenvector
  have hn := (Module.End.hasEigenvector_iff.mp hv).2
  have he : A.val *ᵥ v = x • v := hv.apply_eq_smul
  refine ⟨x,v,?_,hn,he⟩
  intro hz
  have h : A⁻¹.val *ᵥ A.val *ᵥ v = v := by rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
  rw [he,hz,zero_smul,mulVec_zero] at h
  exact hn h.symm

theorem choose_eigen_field [Finite k] (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (F : IntermediateField k (AlgebraicClosure k)) [Finite F] :
    ∃ E : IntermediateField k (AlgebraicClosure k), Finite E ∧ F ≤ E ∧
      (∃ z : E, z^2+z=1) ∧ SplitMatrices ι (algebraMap k E) := by
  classical
  let L := AlgebraicClosure k
  obtain ⟨z,hz⟩ := quadratic_root (K:=L)
  choose x v h using fun A : GL ι k => eigenpair (GeneralLinearGroup.map (algebraMap k L) A)
  let a : F ⊕ Option (GL ι k × Option ι) → L
    | .inl y => y.val
    | .inr none => z
    | .inr (some (A,none)) => x A
    | .inr (some (A,some i)) => v A i
  obtain ⟨E,hE,ha⟩ := exists_finite_residue_field_of_values (k:=k) a
  refine ⟨E,hE,fun y hy => ha (.inl ⟨y,hy⟩),⟨⟨z,ha (.inr none)⟩,Subtype.ext hz⟩,?_⟩
  intro A
  let x₀ : E := ⟨x A,ha (.inr (some (A,none)))⟩
  let v₀ : ι → E := fun i => ⟨v A i,ha (.inr (some (A,some i)))⟩
  have hx : x₀ ≠ 0 := fun he => (h A).1 (congrArg Subtype.val he)
  refine ⟨Units.mk0 x₀ hx,v₀,fun he => (h A).2.1 (funext fun i =>
    congrArg Subtype.val (congrFun he i)),?_⟩
  funext i
  apply E.subtype.injective
  let r : E →+* L := E.subtype
  have hs := r.map_mulVec (GeneralLinearGroup.map (algebraMap k E) A).val v₀ i
  change r _ = r (x₀ * v₀ i)
  rw [hs,map_mul]
  exact congrFun (h A).2.2 i

end NewProof.Local
