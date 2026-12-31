module

public import AdicRepresentationLimit

@[expose] public section


/-! Pointwise fixed-buffer agreement of successive finite representations
produces all the compatible reductions used in the adic limit. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R : Type*} [CommRing R] (I : Ideal R)
  {α G : Type*} [Fintype α] [DecidableEq α] [Group G]
  (N b : ℕ) (P : ∀ s : ℕ, G →* GL α (R ⧸ I ^ (N + s)))

def bufferedReduction (s m : ℕ) (h : m ≤ N + s) : G →* GL α (R ⧸ I ^ m) :=
  (GeneralLinearGroup.map (Ideal.Quotient.factorPow I h)).comp (P s)

variable (hP : ∀ s m (h : m + b ≤ N + s),
    bufferedReduction I N P (s + 1) m (by omega) = bufferedReduction I N P s m (by omega))

private theorem factorPow_comp_factorPow {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow I hlm).comp (Ideal.Quotient.factorPow I hmn) =
      Ideal.Quotient.factorPow I (hlm.trans hmn) := by
  apply RingHom.ext
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

include hP in
theorem bufferedReduction_stable (s t m : ℕ) (hst : s ≤ t) (hs : m + b ≤ N + s) :
    bufferedReduction I N P t m (by omega) = bufferedReduction I N P s m (by omega) := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ t hst ih => exact (hP t m (by omega)).trans ih

/-- At precision m stabilization starts at max(N,m+b), the first
height at which the adjacent agreement includes precision m. -/
def bufferedStableTower (m : ℕ) : G →* GL α (R ⧸ I ^ m) :=
  bufferedReduction I N P (m + b - N) m (by omega)

include hP in
theorem bufferedStableTower_eq (s m : ℕ) (h : m + b ≤ N + s) :
    bufferedStableTower I N b P m = bufferedReduction I N P s m (by omega) :=
  (bufferedReduction_stable I N b P hP (m + b - N) s m (by omega) (by omega)).symm

include hP in
theorem bufferedStableTower_compat {m n : ℕ} (hmn : m ≤ n) (g : G) :
    GeneralLinearGroup.map (Ideal.Quotient.factorPow I hmn) (bufferedStableTower I N b P n g) =
      bufferedStableTower I N b P m g := by
  rw [bufferedStableTower_eq I N b P hP (n + b - N) m (by omega)]
  change GeneralLinearGroup.map (Ideal.Quotient.factorPow I hmn)
      (GeneralLinearGroup.map (Ideal.Quotient.factorPow I (show n ≤ N + (n + b - N) by omega))
        (P (n + b - N) g)) = _
  rw [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, factorPow_comp_factorPow]
  rfl

variable [IsAdicComplete I R]

/-- The original sequence of changing finite representations defines a
single representation with all the stabilized reductions. -/
def bufferedAdicRepresentation : G →* GL α R :=
  adicRepresentation I (bufferedStableTower I N b P) (bufferedStableTower_compat I N b P hP)

theorem bufferedAdicRepresentation_reduce (s m : ℕ) (h : m + b ≤ N + s) (g : G) :
    GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ m)) (bufferedAdicRepresentation I N b P hP g) =
      bufferedReduction I N P s m (by omega) g :=
  (adicRepresentation_reduce _ _ _ g m).trans (congrArg (fun f : G →* GL α (R ⧸ I ^ m) => f g)
    (bufferedStableTower_eq I N b P hP s m h))

theorem bufferedAdicRepresentation_det (δ : G →* Rˣ) (g : G)
    (hδ : ∀ s, GeneralLinearGroup.det (P s g) = Units.map (Ideal.Quotient.mk (I ^ (N + s))) (δ g)) :
    GeneralLinearGroup.det (bufferedAdicRepresentation I N b P hP g) = δ g := by
  apply adicRepresentation_det
  intro m
  change GeneralLinearGroup.det (GeneralLinearGroup.map (Ideal.Quotient.factorPow I
    (show m ≤ N + (m + b - N) by omega)) (P (m + b - N) g)) = _
  rw [GeneralLinearGroup.map_det, hδ]
  rfl

theorem bufferedAdicRepresentation_continuous [TopologicalSpace R] [TopologicalSpace G] [IsTopologicalGroup G]
    (hI : IsAdic I) (hcont : ∀ s, IsLocallyConstant (P s : G → GL α (R ⧸ I ^ (N + s)))) :
    Continuous (bufferedAdicRepresentation I N b P hP) := by
  apply adicRepresentation_continuous _ _ _ hI
  intro m
  exact (hcont (m + b - N)).comp (GeneralLinearGroup.map (Ideal.Quotient.factorPow I
    (show m ≤ N + (m + b - N) by omega)))

#print axioms bufferedStableTower_compat
#print axioms bufferedAdicRepresentation_reduce
#print axioms bufferedAdicRepresentation_det
#print axioms bufferedAdicRepresentation_continuous

end LiftingAudit
