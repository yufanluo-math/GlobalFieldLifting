module

public import NewProof.DiagonalBound

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Integral coboundary tests imply their scalar extensions. -/
noncomputable section
namespace NewProof.Diagonal
open Matrix LiftingAudit
variable {R G ι : Type*} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]
  (ρ : G →* GL ι R) (tests : Set (G × (ι → R)))

theorem extend_coboundary_tests (h : ∀ v : ι → R, Passes tests (matrixCoboundaryFunction ρ v))
    {S : Type*} [CommRing S] [Algebra R S] (v : ι → S) :
    Passes tests (matrixCoboundaryFunction (CoeffRep ρ S) v) := by
  intro t ht
  let A := (ρ t.1).val - 1
  have hA (i : ι) : ∑ j, t.2 j * A j i = 0 := by
    let e : ι → R := fun a => if a = i then 1 else 0
    have he := h e t ht
    have hf : matrixCoboundaryFunction ρ e t.1 = A * replicateCol Unit e := by
      rw [matrixCoboundaryFunction,show A = (ρ t.1).val - 1 from rfl,Matrix.sub_mul,Matrix.one_mul]
    simpa [hf, Matrix.mul_apply,e,mul_ite] using he
  have he : matrixCoboundaryFunction (CoeffRep ρ S) v t.1 =
      (algebraMap R S).mapMatrix A * replicateCol Unit v := by
    rw [matrixCoboundaryFunction,show A = (ρ t.1).val - 1 from rfl,map_sub,map_one,
      Matrix.sub_mul,Matrix.one_mul]
    rfl
  simp only [he,Matrix.mul_apply,RingHom.mapMatrix_apply,Matrix.map_apply,replicateCol_apply,
    Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_mul]
  simp only [← map_mul,← map_sum,hA,map_zero,zero_mul]

#print axioms extend_coboundary_tests
end NewProof.Diagonal
