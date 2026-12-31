module

public import NewProof.SelmerCompactPT

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The coefficient identification at a matrix window preserves Cartier duals. -/
noncomputable section
namespace NewProof.Selmer.Standard
open Matrix LiftingAudit NewProof.Window
open scoped MatrixGroups NewProof.Window
set_option maxRecDepth 6500
set_option maxHeartbeats 290000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {T D : Action R G} {p m j : ℕ} [Fact p.Prime] {ε : G →* ℤ_[p]ˣ}


def changeDual (e : FiniteDual T D ε j) (U : Action R G)
    (E : T.M ≃ₗ[R] U.M) (he : ∀ g x, E (T.act g x) = U.act g (E x)) :
    FiniteDual U D ε j where
  finiteT := by have := e.finiteT; exact Finite.of_equiv T.M E.toEquiv
  finiteD := e.finiteD
  torsionT := fun x => by
    obtain ⟨a,rfl⟩ := E.surjective x
    rw [← map_nsmul,e.torsionT,map_zero]
  torsionD := e.torsionD
  e := ⟨e.e.pair.comp E.symm.toAddMonoidHom,fun r x y => by
    change e.e.pair (E.symm x) (r • y) = e.e.pair (E.symm (r • x)) y
    rw [map_smul E.symm,e.e.balanced]⟩
  perfect := by
    constructor
    · intro x y h
      apply e.perfect.1
      apply AddMonoidHom.ext
      intro a
      have t : e.e.pair (E.symm (E a)) x = e.e.pair (E.symm (E a)) y :=
        DFunLike.congr_fun h (E a)
      rwa [E.symm_apply_apply] at t
    · intro f
      obtain ⟨x,h⟩ := e.perfect.2 (f.comp E.toAddMonoidHom)
      refine ⟨x,AddMonoidHom.ext ?_⟩
      intro a
      have t : e.e.pair (E.symm a) x = f (E (E.symm a)) := DFunLike.congr_fun h (E.symm a)
      rw [E.apply_symm_apply] at t
      exact t
  twist := by
    intro g x y
    obtain ⟨a,rfl⟩ := E.surjective x
    change e.e.pair (E.symm (U.act g (E a))) (D.act g y) =
      cycloRep j (ε g) • e.e.pair (E.symm (E a)) y
    rw [← he,E.symm_apply_apply,E.symm_apply_apply,e.twist]

variable {n : Type} [Fintype n] [DecidableEq n] {π : R}
  (Q : G →* GL n (Coeff π j)) (hQ : IsLocallyConstant Q)

def onMatrices : Action R G where
  M := ModuleCat.of R (principalTraceZero n (Coeff π j))
  act := {
    toFun := fun g => (adjoint Q g).restrictScalars R
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g h => by rw [map_mul]; rfl }
  lc x := hQ.comp (fun a => traceZeroConjugation a x)

#print axioms changeDual
#print axioms onMatrices
end NewProof.Selmer.Standard
