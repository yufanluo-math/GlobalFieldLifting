module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section


/-! The graph of a continuous cocycle is a homomorphism into the
actual topological semidirect product used in the compact argument. -/

noncomputable section

namespace LiftingAudit

variable {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)

local notation "P" => SemidirectProduct N G φ

def cocycleGraph (f : G → N) (h₁ : f 1 = 1)
    (hf : ∀ g h, f (g * h) = f g * φ g (f h)) : G →* P where
  toFun g := ⟨f g, g⟩
  map_one' := SemidirectProduct.ext h₁ rfl
  map_mul' g h := SemidirectProduct.ext (hf g h) rfl

variable [TopologicalSpace N] [TopologicalSpace G]

instance semidirectProductTopology : TopologicalSpace P :=
  TopologicalSpace.induced (SemidirectProduct.equivProd : P ≃ N × G) inferInstance

private theorem semidirectLeft_continuous : Continuous (fun x : P => x.left) :=
  continuous_fst.comp (show Continuous (SemidirectProduct.equivProd : P ≃ N × G) from
    continuous_induced_dom)

private theorem semidirectRight_continuous : Continuous (fun x : P => x.right) :=
  continuous_snd.comp (show Continuous (SemidirectProduct.equivProd : P ≃ N × G) from
    continuous_induced_dom)

theorem continuous_cocycleGraph (f : G → N) (h₁ : f 1 = 1)
    (hf : ∀ g h, f (g * h) = f g * φ g (f h)) (hcont : Continuous f) :
    Continuous (cocycleGraph φ f h₁ hf) :=
  continuous_induced_rng.mpr (hcont.prodMk continuous_id)

theorem cocycleGraph_closed [T2Space N] (f : G → N) (h₁ : f 1 = 1)
    (hf : ∀ g h, f (g * h) = f g * φ g (f h)) (hcont : Continuous f) :
    IsClosed (Set.range (cocycleGraph φ f h₁ hf)) := by
  have heq : Set.range (cocycleGraph φ f h₁ hf) = {z : P | z.left = f z.right} := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      rfl
    · intro hz
      exact ⟨z.right, SemidirectProduct.ext hz.symm rfl⟩
  rw [heq]
  exact isClosed_eq (semidirectLeft_continuous φ) (hcont.comp (semidirectRight_continuous φ))

theorem semidirectProduct_isTopologicalGroup [IsTopologicalGroup N] [IsTopologicalGroup G]
    (hφ : Continuous fun x : G × N => φ x.1 x.2) : IsTopologicalGroup P where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    have hnl : Continuous (fun x : P × P => x.1.left) :=
      (semidirectLeft_continuous φ).comp continuous_fst
    have hnr : Continuous (fun x : P × P => x.2.left) :=
      (semidirectLeft_continuous φ).comp continuous_snd
    have hgl : Continuous (fun x : P × P => x.1.right) :=
      (semidirectRight_continuous φ).comp continuous_fst
    have hgr : Continuous (fun x : P × P => x.2.right) :=
      (semidirectRight_continuous φ).comp continuous_snd
    exact (hnl.mul (hφ.comp (hgl.prodMk hnr))).prodMk (hgl.mul hgr)
  continuous_inv := by
    apply continuous_induced_rng.mpr
    have hn := (semidirectLeft_continuous φ).inv
    have hg := (semidirectRight_continuous φ).inv
    exact (hφ.comp (hg.prodMk hn)).prodMk hg

#print axioms continuous_cocycleGraph
#print axioms cocycleGraph_closed
#print axioms semidirectProduct_isTopologicalGroup

end LiftingAudit
