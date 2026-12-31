module

public import NewProof.SelmerDualityLaw

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Reciprocity from the compact transpose

The restriction tuple of a global cocycle has zero class in the
shifted cone. The preimage is its negative with zero local terms.
-/
noncomputable section
namespace NewProof.Selmer.Standard
open Matrix LiftingAudit NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 8000
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 55000
variable {R G V : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {L : V → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v))
  (T D : Action R G)
open ContinuousRingLowDegree
variable [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]
  {n : Type} [Fintype n] [DecidableEq n] {π : R} {j : ℕ}
  (Q : G →* GL n (Coeff π j)) (hQ : IsLocallyConstant Q)

  (e : T.M ≃ₗ[R] principalTraceZero n (Coeff π j))
  (he : ∀ g x, e (T.act g x) = adjoint Q g (e x))

def restrictCycles (z : T.cycles) : ∀ v, allCycles loc hloc Q hQ v :=
  fun v => ⟨(bridge loc hloc T Q hQ e he v).cycles (T.resZ (loc v) (hloc v) z),trivial⟩

lemma boundary_zero (z : T.cycles) :
    localBoundary (cone loc hloc Q hQ) (allCycles loc hloc Q hQ)
      (restrictCycles loc hloc T Q hQ e he z) = 0 := by
  let F := cone loc hloc Q hQ
  let f : C1 G (principalTraceZero n (Coeff π j)) :=
    ⟨fun g => -e (z.val g),(z.property.1.comp (fun x => -e x)).continuous⟩
  refine Eq.trans ?_ (show F.cl (F.d (f,0)) = 0 from
    ConeClass.cl_bdy _ _ _ _ _ _ _ _ _ _)
  apply congrArg F.cl
  apply Subtype.ext
  apply Prod.ext
  · apply ContinuousMap.ext
    rintro ⟨g,h⟩
    change 0 = adjoint Q g (-e (z.val h)) - -e (z.val (g*h)) + -e (z.val g)
    rw [z.property.2,map_add,he, map_neg]
    abel
  · funext v
    apply ContinuousMap.ext
    intro g
    change e (z.val (loc v g)) =
      - -e (z.val (loc v g)) - (adjoint Q (loc v g) 0 - 0)
    rw [neg_neg,map_zero,sub_zero,sub_zero]

variable [Fintype V]

theorem CompactLaw.reciprocity {t : LocalPairings loc hloc T D}
    (C : CompactLaw loc hloc T D Q hQ t e he) (x : T.H1) (y : D.H1) :
    ∑ v, (t v).pair (res loc hloc T v x) (res loc hloc D v y) = 0 := by
  obtain ⟨z,rfl⟩ := T.d.range.mkQ_surjective x
  let w := restrictCycles loc hloc T Q hQ e he z
  have h := (C.transpose w y).mp (by
    rw [show localBoundary _ _ w = 0 from boundary_zero loc hloc T Q hQ e he z,map_zero]
    rfl)
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
  change (t v).pair ((atLocal loc hloc T v).cl (T.resZ (loc v) (hloc v) z)) _ =
    (t v).pair ((atLocal loc hloc T v).cl ((bridge loc hloc T Q hQ e he v).cycles.symm
      ((bridge loc hloc T Q hQ e he v).cycles (T.resZ (loc v) (hloc v) z)))) _
  rw [AddEquiv.symm_apply_apply]

#print axioms boundary_zero
#print axioms CompactLaw.reciprocity
end NewProof.Selmer.Standard
