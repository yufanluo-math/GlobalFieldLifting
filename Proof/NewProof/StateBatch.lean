module

public import NewProof.StateFamily

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Realizing the input of Batch.advance. The bound is computed before
constructing the induction hypothesis on D × I. -/
noncomputable section
namespace NewProof.Trunc
open NewProof.Graded NewProof.Moving NewProof.Inertia Matrix Finset
open NewProof.Mixed (localFrob localTame PrimeData)
variable {D I G P B Γ E ι k L : Type} [Field k] [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [Group Γ] [CommGroup E] [DecidableEq P]
    {X : Sites G P B} {σ : G →* Γ} {ρ : G →* GL ι k} {ε : G →* E}
    {p j h r : ℕ} [Fact p.Prime] [CharP k p]
variable {W : Base X σ ρ ε p r h} [Fintype D] [DecidableEq D] [Fintype L]
    {t : L → B} {b : B} {θ : G →* Vec D (p^r)} {u : Shape D ι k h}
    {V : X.decomp b →* GL ι (Alg D k h)}

open NewProof.Blocks

namespace State
variable [Fintype I] [DecidableEq I] (F : State W (D × I) t j) (le : j+1 ≤ h)


def bound (ι k D : Type) [Fintype ι] [Field k] [Fintype D]
    (p r : ℕ) [Fact p.Prime] [CharP k p] (hj : 1 ≤ j) : ℕ :=
  costBound ι k D p r hj + costBound ι k D p r (Nat.le_add_left 1 j)

variable [Finite E] [Finite k]

def batch (F : State W (D × I) t j) (le : j+1 ≤ h) :
    Batch X σ ρ (requested W D le) t I p (bound ι k D p r F.hj) F.hj where
  joint := F.atStage
  target := F.atLocal le
  continuous := F.global_lc
  supported := F.global_supp
  coord := F.global_kernel
  residual := F.global_res
  det := F.stage_det le
  lift := F.stage_lift le
  lc := F.local_lc le
  degree g := (read_matrix_pair (ρ := ρ) (ε := ε) F.hj (F.A g) F.θ g).mono
    (Nat.le_add_right _ _)
  degree_local i x := by
    apply Read.pull Subtype.val Subtype.val_injective
    exact (read_matrix_pair (ρ := ρ) (ε := ε) (Nat.le_add_left 1 j)
      (redGL le (F.localRep i x)) F.θ x).mono (Nat.le_add_left _ _)
  origin g := (specGL_empty F.hj (F.A g)).trans (congrArg _ (F.residual g))
  origin_det := F.zero_det le
  origin_local i x := by
    change specGL (j+1) ∅ (redGL le (F.localRep i x)) = _
    rw [specGL_empty (Nat.le_add_left 1 j),red_res,F.res_target]

theorem batch_marks (s : Finset I) (hn : s.Nonempty) :
    Marks σ.ker ((MonoidHom.fst _ _).comp ((F.batch le).joint s)) F.lb :=
  F.marked_image.specialize hn

theorem selected_target (s : Finset I) (hn : s.Nonempty) (i : L) (x : X.decomp (t i)) :
    mat ι (requested W D le) ((F.batch le).target s i x) =
      redGL le ((F.select s hn).localRep i x) :=
  (red_specGL le s (F.localRep i x)).symm

#print axioms batch
#print axioms batch_marks
end State
end NewProof.Trunc
end
