module

public import NewProof.LocalDivide
public import NewProof.SelmerConjugation
public import TheSameRealIntegralInvolutionLatticeHasItsOriginalSignatureRank433
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The integral anti-invariant lattice at a real place, as actual
matrix cochains. Coboundaries here include those of arbitrary matrices,
even when division by the rank is not integral. -/
noncomputable section
namespace NewProof.Local
open Matrix IsLocalRing LiftingAudit

variable {R G ι : Type} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]
  {π : R} {w d t : ℕ} {σ : G →* GL ι R} {c : G}

def rawMatrix : (G → principalTraceZero ι R) →ₗ[R] Cochain G ι R where
  toFun z g := (z g).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Group G] [DecidableEq ι] in
theorem rawMatrix_injective : Function.Injective (rawMatrix (G := G) (ι := ι) (R := R)) :=
  fun _ _ h => funext fun g => Subtype.ext (congrFun h g)

def realZ (c : G) (σ : G →* GL ι R) :=
  (integralRealInvolutionLattice433 c σ).map rawMatrix

theorem mem_realZ {z : Cochain G ι R} :
    z ∈ realZ c σ ↔ z 1 = 0 ∧ Frame.act (σ c) (z c) = -(z c) ∧ ∀ g, (z g).trace = 0 := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨congrArg Subtype.val hz.1, congrArg Subtype.val hz.2, fun g => (z g).property⟩
  · rintro ⟨h₁,hc,ht⟩
    exact ⟨fun g => ⟨z g, ht g⟩, ⟨Subtype.ext h₁, Subtype.ext hc⟩,rfl⟩

theorem realZ_cobound (hs : c*c = 1) (B : Matrix ι ι R) : matrixCobound σ B ∈ realZ c σ := by
  apply mem_realZ.mpr
  refine ⟨by simp [matrixCobound],?_,?_⟩
  · have he : Frame.act (σ c) (Frame.act (σ c) B) = B := by
      have hu : σ c * σ c = 1 := by rw [← map_mul,hs,map_one]
      have hv : (σ c)⁻¹ * (σ c)⁻¹ = 1 := by rw [← _root_.mul_inv_rev, hu, inv_one]
      have hv' : (σ c)⁻¹.val * (σ c)⁻¹.val = 1 := congrArg Units.val hv
      have hu' : (σ c).val * (σ c).val = 1 := congrArg Units.val hu
      change (σ c).val * ((σ c).val * B * (σ c)⁻¹.val) * (σ c)⁻¹.val = B
      simp only [mul_assoc]
      rw [hv',mul_one,← mul_assoc,hu',one_mul]
    change Frame.act (σ c) (B - Frame.act (σ c) B) = -(B - Frame.act (σ c) B)
    rw [map_sub, he, neg_sub]
  · intro g
    rw [matrixCobound,Matrix.trace_sub, Matrix.trace_mul_cycle,Units.inv_mul,one_mul,sub_self]

variable [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R]
  [TopologicalSpace G] [DiscreteTopology G]

def realLattice (hp : π ≠ 0) (hs : c*c = 1) (hg : ∀ g, g = 1 ∨ g = c)
    (hd : Module.finrank R (integralRealInvolutionLattice433 c σ) = t) :
    Lattice π t σ := by
  classical
  have : Finite G := by
    apply Finite.of_surjective (fun b : Bool => if b then c else 1)
    intro g
    rcases hg g with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  let : Fintype G := Fintype.ofFinite G
  refine {
    Z := realZ c σ
    finite := inferInstance
    free := inferInstance
    rank := (Submodule.equivMapOfInjective _ rawMatrix_injective
      (integralRealInvolutionLattice433 c σ)).finrank_eq.symm.trans hd
    continuous := fun _ _ => continuous_of_discreteTopology
    trace := fun _ hz => (mem_realZ.mp hz).2.2
    cocycle := ?_
    saturated := ?_
    cobound := realZ_cobound hs }
  · intro z hz g h
    obtain ⟨h₁,hc,_⟩ := mem_realZ.mp hz
    change (σ c).val * z c * (σ c)⁻¹.val = -z c at hc
    rcases hg g with rfl | rfl <;> rcases hg h with rfl | rfl <;>
      simp only [hs,h₁,hc,one_mul,mul_one,map_one,inv_one,Units.val_one,zero_add,
        add_zero,mul_zero,zero_mul,add_neg_cancel]
  · intro z hz
    obtain ⟨h₁,hc,ht⟩ := mem_realZ.mp hz
    apply mem_realZ.mpr
    refine ⟨smul_right_injective (Matrix ι ι R) hp (h₁.trans (smul_zero π).symm),?_,?_⟩
    · apply smul_right_injective (Matrix ι ι R) hp
      change π • Frame.act (σ c) (z c) = π • (-z c)
      rw [← map_smul, smul_neg]
      exact hc
    · intro g
      have he : Matrix.trace (π • z g) = 0 := ht g
      rw [Matrix.trace_smul,smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_left hp

end NewProof.Local
