module

public import NewProof.MovingNumberBrauerLaw

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Applications of Brauer reciprocity

Both the last-prime splitting criterion and the sum over the compact
support list follow from a single global formula.
-/
noncomputable section
namespace NewProof.Moving.Number
open Inertia
set_option maxRecDepth 6000
set_option maxHeartbeats 280000
variable {G P B : Type} [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
  {m : ℕ} {ε : G →* (ZMod m)ˣ} {inv : Invariants X m} {Sa : Finset P}

open Finset

variable [IsTopologicalGroup G] [NeZero m]

def BrauerLaw.input (br : BrauerLaw X ε inv) (away : Away X Sa)
    (lc : IsLocallyConstant ε) (cover : Function.Surjective X.prime) :
    BrauerInput X ε Sa := by
  let d := Function.surjInv cover
  have hd : ∀ v, X.prime (d v) = v := Function.surjInv_eq cover
  refine ⟨fun c v => inv (d v) (restrict₂ X (d v) c),?_,?_,?_⟩
  · intro c hc r
    have h := closed_of_two hc
    obtain ⟨u,hu,_⟩ := br.sum c hc.lc h
    rw [hu,hd,← hu r]
    exact br.local_split hc.lc h
  · intro c hc
    obtain ⟨u,hu,T,ht,h⟩ := br.sum c hc.lc (closed_of_two hc)
    simpa only [hu,hd] using (show ∃ W : Finset P, (∀ v ∉ W, u v = 0) ∧ ∑ v ∈ W, u v = 0 from
      ⟨T,ht,h⟩)
  · intro c hc r hr eu h
    have cl := closed_of_two hc
    obtain ⟨u,hu,_⟩ := br.sum c hc.lc cl
    rw [hu,hd,← hu r]
    exact br.unram away lc hr eu _ (restrict_lc hc.lc) (restrict_unram h) (restrict_closed cl)

variable [DecidableEq P]

theorem BrauerLaw.reciprocity (br : BrauerLaw X ε inv) (away : Away X Sa)
    (lc : IsLocallyConstant ε) (cover : Function.Surjective X.prime)
    (s : X.Supported Sa ε) : Temporary.PT.Reciprocity X Sa ε inv := by
  intro L _ t dt sub c hc hu h
  obtain ⟨u,eq,T,ht,hsum⟩ := br.sum c hc h
  have ho : ∀ v ∉ places X t, u v = 0 := by
    intro v hv
    obtain ⟨r,rfl⟩ := cover v
    have hr : X.prime r ∉ Sa := fun e => hv (sub e)
    rw [← eq r]
    exact br.unram away lc hr (s r hr) _ (restrict_lc hc)
      (fun g hg x y => hu r hv g hg x y) (restrict_closed h)
  calc
    _ = ∑ v ∈ places X t, u v := by
      rw [places,Finset.sum_image (show Set.InjOn (X.prime ∘ t) ↑(univ : Finset L)
        from dt.injOn)]
      exact Finset.sum_congr rfl (fun i _ => eq (t i))
    _ = ∑ v ∈ places X t ∪ T, u v :=
      Finset.sum_subset subset_union_left (fun v _ h => ho v h)
    _ = ∑ v ∈ T, u v :=
      (Finset.sum_subset subset_union_right (fun v _ h => ht v h)).symm
    _ = 0 := hsum

#print axioms BrauerLaw.input
#print axioms BrauerLaw.reciprocity
end NewProof.Moving.Number
