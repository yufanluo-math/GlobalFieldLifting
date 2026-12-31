module

public import NewProof.Window
public import NewProof.SelmerCone

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# From a compact class to exact local corrections

This file uses the same cone and the two lifting problems as Lemma 2.2.
The local tuple represents a class in the range of the local map. Taking
a preimage of the difference in the cone gives the cochain f and the
degree-zero local terms t. Their signs determine the corrected matrices.
-/

noncomputable section
namespace NewProof.Selmer
open Matrix LiftingAudit NewProof.Window ContinuousRingLowDegree ContinuousCompactObstruction
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 6500

variable {R I G V : Type} [CommRing R] [Fintype I] [DecidableEq I]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)] [∀ v, IsTopologicalGroup (L v)]
  {π : R} {l m : ℕ} (F : Family π I G L l)

local notation "A" n => PrincipalAdicQuotient π n
local notation "T" => principalTraceZero I (A l)

/-- Local cocycles for the fixed action. -/
abbrev localCycles (v : V) := Z1 (A l) (L v) T
  (localAction (A l) G T V L F.loc (adjoint F.Q) v)
  (continuous_localAction (A l) G T V L F.loc F.hloc (adjoint F.Q)
    (adjoint_continuous F.Q F.hQ) v)

abbrev localD (v : V) := zeroToZ1 (A l) (L v) T
  (localAction (A l) G T V L F.loc (adjoint F.Q) v)
  (continuous_localAction (A l) G T V L F.loc F.hloc (adjoint F.Q)
    (adjoint_continuous F.Q F.hQ) v)

abbrev Conditions := ∀ v, Submodule (A l) (localCycles F v)

abbrev localBoundary (Z : Conditions F) :=
  localMap (A l) G T V L F.loc F.hloc (adjoint F.Q) (adjoint_continuous F.Q F.hQ) Z

variable {F} [IsDomain R]
local notation "E" => principalTraceZeroExp π m l

/-- A lift at height m+l, with a chosen allowable correction on each
local target. Here m is the base height of the shorter problem. -/
theorem corrected_matrices (hπ : π ≠ 0) (i : I) (D : F.Problem m)
    (Z : Conditions F) (cobound : ∀ v t, localD F v t ∈ Z v)
    (hobs : D.obstruction hπ i ∈ (localBoundary F Z).range) :
    ∃ P : G →* GL I (A (m+l)),
      IsLocallyConstant (P : G → GL I (A (m+l))) ∧
      (∀ g, red π (Nat.le_add_right m l) (P g) = D.P g) ∧
      (∀ g, GeneralLinearGroup.det (P g) = D.δ g) ∧
      ∀ v, ∃ z : Z v, ∀ x,
        P (F.loc v x) = insertSectionCoefficient (E D.width) (z.val.val x) * D.σ v x := by
  obtain ⟨s⟩ := D.has_section i
  obtain ⟨z, hz⟩ := Family.Problem.exists_cycle hπ s
  rw [D.class_eq hπ i hz] at hobs
  obtain ⟨f,k,glob,loc⟩ := cone_correction (A l) G T V L F.loc F.hloc (adjoint F.Q)
    (adjoint_continuous F.Q F.hQ) Z cobound z hobs
  let ε := principalTraceZeroExp (ι := I) π m l D.width
  let u : G → T := fun g => -f g
  let p := sectionCorrect ε s.s u
  have mul (g h : G) : p (g*h) = p g * p h := by
    have step := sectionCorrect_defect ε s.s (principalSectionAction π m l s.s)
      (principalSectionAction_conj π m l D.width s.s)
      (fun a b => z.val.1 (a,b)) hz.glob u g h
    have zero : z.val.1 (g,h) + sectionOneDifferential
        (principalSectionAction π m l s.s) u g h = 0 := by
      rw [glob, sectionOneDifferential, Family.Problem.common_action s]
      dsimp only [u]
      rw [map_neg]
      abel
    rw [zero, show insertSectionCoefficient ε (0 : T) = 1 from map_one ε, one_mul] at step
    exact step.symm
  have lc : IsLocallyConstant u :=
    (IsLocallyConstant.of_discrete (fun x : T => -x)).comp_continuous f.continuous
  refine ⟨MonoidHom.mk' p mul, sectionCorrect_locallyConstant ε s.s u s.lc lc, ?_, ?_, ?_⟩
  · intro g
    exact (sectionCorrect_projection ε s.s (red π (Nat.le_add_right m l))
      (fun x => (principalTraceZeroExp_one π hπ m l D.width x).1) u g).trans (s.proj g)
  · intro g
    exact (sectionCorrect_projection ε s.s GeneralLinearGroup.det
      (fun x => (principalTraceZeroExp_one π hπ m l D.width x).2) u g).trans (s.det g)
  · intro v
    let w : Z v := k v
    refine ⟨w, fun x => ?_⟩
    have step := marked_local_correct ε s.s (F.loc v) (D.σ v) (z.val.2 v) (hz.loc v) u w.val.val x
    have zero : z.val.2 v x + w.val.val x - u (F.loc v x) = 0 := by
      exact sub_eq_zero.mpr (loc v x)
    rw [zero, show insertSectionCoefficient ε (0 : T) = 1 from map_one ε, one_mul] at step
    exact step.symm

#print axioms corrected_matrices
end NewProof.Selmer
