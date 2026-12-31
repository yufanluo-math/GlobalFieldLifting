module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactMatrixReadingsRealizeTheOriginalGroupSimultaneously433
public import Mathlib.Topology.Algebra.Ring.Ideal

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix Topology

variable {P J : Type*} {A : J → Type*} [CommRing P] [∀ j, CommRing (A j)]

/-- Relations holding in all the given evaluations. -/
def diagonalEvaluationIdeal433 (read : ∀ j, P →+* A j) : Ideal P :=
  ⨅ j, RingHom.ker (read j)

/-- The evaluation at `j` on the actual quotient by the common relations. -/
def diagonalQuotientRead433 (read : ∀ j, P →+* A j) (j : J) :
    (P ⧸ diagonalEvaluationIdeal433 read) →+* A j :=
  Ideal.Quotient.lift _ (read j) (fun _ hx => Ideal.mem_iInf.mp hx j)

@[simp] theorem diagonalQuotientRead_mk433 (read : ∀ j, P →+* A j) (j : J) (x : P) :
    diagonalQuotientRead433 read j (Ideal.Quotient.mk _ x) = read j x := rfl

/-- The evaluations distinguish elements of the quotient. -/
theorem diagonalQuotientRead_injective433 (read : ∀ j, P →+* A j) :
    Function.Injective (fun x j => diagonalQuotientRead433 read j x) := by
  intro x y h
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_iInf.mpr
  intro j
  change read j (a - b) = 0
  rw [map_sub, sub_eq_zero]
  exact congrFun h j

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem diagonalQuotientRead_GL_map433 (read : ∀ j, P →+* A j) (j : J) (V : GL ι P) :
    (GeneralLinearGroup.map (diagonalQuotientRead433 read j))
        ((GeneralLinearGroup.map (Ideal.Quotient.mk _)) V) =
      (GeneralLinearGroup.map (read j)) V :=
  GeneralLinearGroup.ext fun _ _ => rfl

/-- The family of evaluations distinguishes invertible matrices on the quotient. -/
theorem diagonalQuotientRead_GL_injective433 (read : ∀ j, P →+* A j) :
    Function.Injective (fun V : GL ι (P ⧸ diagonalEvaluationIdeal433 read) =>
      fun j => GeneralLinearGroup.map (diagonalQuotientRead433 read j) V) := by
  intro U V eq
  apply GeneralLinearGroup.ext
  intro i k
  apply diagonalQuotientRead_injective433 read
  funext j
  exact congrArg (fun M : GL ι (A j) => (M : Matrix ι ι (A j)) i k) (congrFun eq j)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [IsTopologicalRing P] [CompactSpace P]
  [∀ j, TopologicalSpace (A j)] [∀ j, T2Space (A j)]

/-- The actual common quotient carries a continuous representation specializing
to all original matrices, on the same group and in the same frame. -/
theorem compactDiagonalQuotient_universalMatrices433
    (read : ∀ j, P →+* A j) (cr : ∀ j, Continuous (read j))
    (ρ : ∀ j, G →* GL ι (A j)) (cρ : ∀ j, Continuous (ρ j))
    (T : Finset G) (K : Subgroup G)
    (dense : (Subgroup.closure ((T : Set G) ∪ (K : Set G))).topologicalClosure = ⊤)
    (atT : ∀ g ∈ T, ∃ U : GL ι P, ∀ j, GeneralLinearGroup.map (read j) U = ρ j g)
    (atK : ∀ g ∈ K, ∀ j, ρ j g = 1) :
    ∃! U : G →* GL ι (P ⧸ diagonalEvaluationIdeal433 read),
      Continuous U ∧ ∀ j, (GeneralLinearGroup.map (diagonalQuotientRead433 read j)).comp U = ρ j := by
  let I := diagonalEvaluationIdeal433 read
  let Q := P ⧸ I
  let q := Ideal.Quotient.mk I
  let e := diagonalQuotientRead433 read
  have hq := (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap
  have ce (j : J) : Continuous (e j) := hq.continuous_iff.mpr (cr j)
  let : CompactSpace Q := ⟨by
    have hc := isCompact_range hq.continuous
    rwa [Set.range_eq_univ.mpr Ideal.Quotient.mk_surjective] at hc⟩
  have he := diagonalQuotientRead_injective433 read
  let : T2Space Q := T2Space.of_injective_continuous he (continuous_pi ce)
  let : CompactSpace (GL ι Q) := compactSpace_generalLinearGroup433
  let eGL : GL ι Q →* (∀ j, GL ι (A j)) :=
    MonoidHom.pi (fun j => GeneralLinearGroup.map (e j))
  have ceGL : Continuous eGL := continuous_pi fun j => (ce j).generalLinearGroup_map
  have heGL : Function.Injective eGL := diagonalQuotientRead_GL_injective433 read
  obtain ⟨values, hvalues⟩ := Classical.axiomOfChoice <|
    compactReadings_realizeOriginalGroup433 (fun j => GeneralLinearGroup.map (e j))
      (fun j => (ce j).generalLinearGroup_map) ρ cρ T K dense
      (fun g hg => by
        obtain ⟨V, hV⟩ := atT g hg
        exact ⟨GeneralLinearGroup.map q V, fun j => (diagonalQuotientRead_GL_map433 read j V).trans (hV j)⟩) atK
  let U : G →* GL ι Q := {
    toFun := values
    map_one' := by
      apply heGL
      funext j
      exact (hvalues 1 j).trans ((ρ j).map_one.trans (map_one (GeneralLinearGroup.map (e j))).symm)
    map_mul' := fun x y => by
      apply heGL
      funext j
      change GeneralLinearGroup.map (e j) (values (x * y)) =
        GeneralLinearGroup.map (e j) (values x * values y)
      rw [hvalues, map_mul, map_mul, hvalues, hvalues]
  }
  have cU : Continuous U := (ceGL.isClosedEmbedding heGL).isEmbedding.continuous_iff.mpr
    (continuous_pi fun j => by
      change Continuous (fun g => GeneralLinearGroup.map (e j) (values g))
      simpa only [hvalues] using cρ j)
  refine ⟨U, ⟨cU, fun j => MonoidHom.ext (fun g => hvalues g j)⟩, ?_⟩
  rintro V ⟨_, hV⟩
  apply MonoidHom.ext
  intro g
  apply heGL
  funext j
  exact (DFunLike.congr_fun (hV j) g).trans (hvalues g j).symm

#print axioms diagonalQuotientRead_injective433
#print axioms diagonalQuotientRead_GL_injective433
#print axioms compactDiagonalQuotient_universalMatrices433

end LiftingCharZero.PadicFixedDeterminant
