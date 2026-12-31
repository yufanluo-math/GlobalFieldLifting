module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section


/-! Actual generator values of a coboundary and determination of
continuous matrix cocycles by a topological generating tuple. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R G ι I : Type*} [CommRing R] [Group G] [Fintype ι] [DecidableEq ι]
  (ρ : G →* GL ι R) (g : I → G)

def matrixGeneratorBoundary : Matrix (I × ι) ι R :=
  Matrix.of fun i j => ((ρ (g i.1)).val - 1) i.2 j

variable {S : Type*} [CommRing S] (r : R →+* S)

theorem matrixGeneratorBoundary_mulVec (v : ι → S) (i : I) (a : ι) :
    ((matrixGeneratorBoundary ρ g).map r *ᵥ v) (i, a) =
      (((GeneralLinearGroup.map r (ρ (g i))).val * Matrix.replicateCol Unit v) -
        Matrix.replicateCol Unit v) a () := by
  change ∑ j, r (((ρ (g i)).val - 1) a j) * v j =
    (((GeneralLinearGroup.map r (ρ (g i))).val * Matrix.replicateCol Unit v) -
      Matrix.replicateCol Unit v) a ()
  simp only [Matrix.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply,
    Matrix.replicateCol_apply]
  congr 1
  have hmap := congrArg (fun A : Matrix ι ι S => (A * Matrix.replicateCol Unit v) a ())
    (map_one r.mapMatrix)
  change (r.mapMatrix (1 : Matrix ι ι R) * Matrix.replicateCol Unit v) a () =
    ((1 : Matrix ι ι S) * Matrix.replicateCol Unit v) a () at hmap
  rw [Matrix.one_mul] at hmap
  simpa only [Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.replicateCol_apply] using hmap

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]

omit [IsTopologicalRing S] in
theorem matrixCocycle_eq_of_topological_generators (σ : G →* GL ι S)
    (hg : (Subgroup.closure (Set.range g)).topologicalClosure = ⊤)
    (f₁ f₂ : G → Matrix ι Unit S) (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₁one : f₁ 1 = 0) (h₂one : f₂ 1 = 0)
    (h₁prod : ∀ s t, f₁ (s * t) = f₁ s + (σ s).val * f₁ t)
    (h₂prod : ∀ s t, f₂ (s * t) = f₂ s + (σ s).val * f₂ t)
    (hgen : ∀ i, f₁ (g i) = f₂ (g i)) :
    f₁ = f₂ := by
  let U : Subgroup G := {
    carrier := {s | f₁ s = f₂ s}
    one_mem' := h₁one.trans h₂one.symm
    mul_mem' := fun {s t} hs ht => by
      change f₁ (s * t) = f₂ (s * t)
      rw [h₁prod, h₂prod, show f₁ s = f₂ s from hs, show f₁ t = f₂ t from ht]
    inv_mem' := fun {s} hs => by
      change f₁ s⁻¹ = f₂ s⁻¹
      have ha := h₁prod s⁻¹ s
      have hb := h₂prod s⁻¹ s
      rw [inv_mul_cancel, h₁one, show f₁ s = f₂ s from hs] at ha
      rw [inv_mul_cancel, h₂one] at hb
      exact add_right_cancel (ha.symm.trans hb) }
  have hclosed : IsClosed (U : Set G) := isClosed_eq h₁ h₂
  have hu : (Subgroup.closure (Set.range g)).topologicalClosure ≤ U :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le U).mpr (by
      rintro _ ⟨i, rfl⟩
      exact hgen i)) hclosed
  apply funext
  intro s
  exact hu (hg.symm ▸ Subgroup.mem_top s)

end LiftingAudit
