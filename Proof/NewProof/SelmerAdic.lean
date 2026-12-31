module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compatible matrix reductions and the adic limit

The two sections adapt the earlier project's AdicRepresentationLimit.lean
and BufferedRepresentationLimit.lean, respectively. The proofs are
rechecked here with only Mathlib imports.
-/

/-! Formation of a characteristic-zero representation from compatible
finite representations uses adic completeness on matrix entries. -/

noncomputable section

namespace NewProof.Selmer

open Matrix

variable {R : Type*} [CommRing R] (I : Ideal R) [IsAdicComplete I R]

private theorem exists_adicEntry (a : ∀ n : ℕ, R ⧸ I ^ n)
    (ha : ∀ {m n} (hmn : m ≤ n), Ideal.Quotient.factorPow I hmn (a n) = a m) :
    ∃ x : R, ∀ n, Ideal.Quotient.mk (I ^ n) x = a n := by
  choose f hf using fun n => Ideal.Quotient.mk_surjective (I := I ^ n) (a n)
  have hfCauchy : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD (I ^ m • ⊤ : Submodule R R)] := by
    intro m n hmn
    have h := (congrArg (Ideal.Quotient.factorPow I hmn) (hf n)).trans (ha hmn)
    have heq : Ideal.Quotient.mk (I ^ m) (f m) = Ideal.Quotient.mk (I ^ m) (f n) :=
      (hf m).trans h.symm
    exact SModEq.sub_mem.mpr (by simpa only [smul_eq_mul, Ideal.mul_top] using Ideal.Quotient.eq.mp heq)
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' f hfCauchy
  refine ⟨x, fun n => ?_⟩
  have h := SModEq.sub_mem.mp (hx n)
  calc
    Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) (f n) := by
      exact (Ideal.Quotient.eq.mpr (by simpa only [smul_eq_mul, Ideal.mul_top] using h)).symm
    _ = a n := hf n

private theorem adicEntry_ext (x y : R)
    (h : ∀ n, Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) y) : x = y := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  exact fun n => SModEq.sub_mem.mpr
    (by simpa only [smul_eq_mul, Ideal.mul_top] using Ideal.Quotient.eq.mp (h n))

variable {α G : Type*} [Fintype α] [DecidableEq α] [Group G]
  (ρ : ∀ m : ℕ, G →* GL α (R ⧸ I ^ m))
  (hρ : ∀ {m n : ℕ} (h : m ≤ n) (g : G),
    GeneralLinearGroup.map (Ideal.Quotient.factorPow I h) (ρ n g) = ρ m g)

include hρ in
private theorem exists_adicMatrix (g : G) :
    ∃ A : Matrix α α R, ∀ m, (Ideal.Quotient.mk (I ^ m)).mapMatrix A = (ρ m g).val := by
  have h (i j : α) : ∃ x : R, ∀ m, Ideal.Quotient.mk (I ^ m) x = (ρ m g).val i j :=
    exists_adicEntry I (fun m => (ρ m g).val i j) (fun {m _} hmn =>
      congrArg (fun u : GL α (R ⧸ I ^ m) => u.val i j) (hρ hmn g))
  choose A hA using h
  exact ⟨A, fun m => Matrix.ext fun i j => hA i j m⟩

private def adicMatrix (g : G) : Matrix α α R := (exists_adicMatrix I ρ hρ g).choose

private theorem reduce_adicMatrix (g : G) (m : ℕ) :
    (Ideal.Quotient.mk (I ^ m)).mapMatrix (adicMatrix I ρ hρ g) = (ρ m g).val :=
  (exists_adicMatrix I ρ hρ g).choose_spec m

private theorem adicMatrix_ext (A B : Matrix α α R)
    (h : ∀ m, (Ideal.Quotient.mk (I ^ m)).mapMatrix A = (Ideal.Quotient.mk (I ^ m)).mapMatrix B) :
    A = B := Matrix.ext fun i j => adicEntry_ext I _ _ (fun m => congrArg (fun C => C i j) (h m))

private def adicMatrixHom : G →* Matrix α α R where
  toFun := adicMatrix I ρ hρ
  map_one' := adicMatrix_ext I _ _ fun m => by rw [reduce_adicMatrix, map_one, map_one]; rfl
  map_mul' g h := adicMatrix_ext I _ _ fun m => by
    rw [map_mul, reduce_adicMatrix, reduce_adicMatrix, reduce_adicMatrix, map_mul]
    rfl

/-- The adic limit of the compatible finite representations. -/
def adicRepresentation : G →* GL α R := MonoidHom.toHomUnits (adicMatrixHom I ρ hρ)

/-- All finite reductions of the limit agree with the supplied tower. -/
theorem adicRepresentation_reduce (g : G) (n : ℕ) :
    GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ n)) (adicRepresentation I ρ hρ g) = ρ n g :=
  Units.ext (reduce_adicMatrix I ρ hρ g n)

/-- The determinant is fixed if all its reductions are fixed. -/
theorem adicRepresentation_det (δ : G →* Rˣ) (g : G)
    (hδ : ∀ n, GeneralLinearGroup.det (ρ n g) = Units.map (Ideal.Quotient.mk (I ^ n)) (δ g)) :
    GeneralLinearGroup.det (adicRepresentation I ρ hρ g) = δ g := by
  apply Units.ext
  apply adicEntry_ext I
  intro n
  have hr := (GeneralLinearGroup.map_det (Ideal.Quotient.mk (I ^ n))
    (adicRepresentation I ρ hρ g)).symm.trans
      ((congrArg GeneralLinearGroup.det (adicRepresentation_reduce I ρ hρ g n)).trans (hδ n))
  exact congrArg Units.val hr

section Continuity

open Filter Topology

variable [TopologicalSpace R] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If all finite reductions are continuous with the discrete topology,
the representation in the adic topology, and its inverse, are continuous. -/
theorem adicRepresentation_continuous (hI : IsAdic I)
    (hcont : ∀ n, IsLocallyConstant (ρ n : G → GL α (R ⧸ I ^ n))) :
    Continuous (adicRepresentation I ρ hρ) := by
  let f : G → Matrix α α R := fun g => (adicRepresentation I ρ hρ g).val
  have hval : Continuous f := by
    apply continuous_matrix
    intro i j
    rw [continuous_iff_continuousAt]
    intro g
    apply ((hI.hasBasis_nhds (f g i j)).tendsto_right_iff).mpr
    intro n _
    filter_upwards [(hcont n).eventually_eq g] with x hx
    have hx' := congrArg (fun A : GL α (R ⧸ I ^ n) => A.val i j) hx
    have hq : (Ideal.Quotient.mk (I ^ n)) (f x i j) = (Ideal.Quotient.mk (I ^ n)) (f g i j) := by
      change ((Ideal.Quotient.mk (I ^ n)).mapMatrix (adicMatrix I ρ hρ x)) i j =
        ((Ideal.Quotient.mk (I ^ n)).mapMatrix (adicMatrix I ρ hρ g)) i j
      rwa [reduce_adicMatrix, reduce_adicMatrix]
    refine ⟨f x i j - f g i j, Ideal.Quotient.eq.mp hq, ?_⟩
    exact (add_comm (f g i j) (f x i j - f g i j)).trans (sub_add_cancel _ _)
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  convert hval.comp continuous_inv using 1
  ext g
  simp only [Function.comp_apply, f, map_inv]

end Continuity

#print axioms adicRepresentation
#print axioms adicRepresentation_reduce
#print axioms adicRepresentation_det
#print axioms adicRepresentation_continuous

end NewProof.Selmer

end

/-! Pointwise fixed-buffer agreement of successive finite representations
produces all the compatible reductions used in the adic limit. -/

noncomputable section

namespace NewProof.Selmer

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

end NewProof.Selmer

end
