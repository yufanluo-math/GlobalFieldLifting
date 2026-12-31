module

public import NewProof.ConeClass
public import NewProof.SelmerPT

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Extraction of the change of the global section and the allowed
local changes from the compact boundary map. -/

noncomputable section
namespace NewProof.Selmer
open ContinuousRingLowDegree ContinuousCompactObstruction NewProof.ConeClass

variable (R G M V : Type) [CommRing R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  (L : V → Type) [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [∀ v, IsTopologicalGroup (L v)] (loc : ∀ v, L v →* G) (hloc : ∀ v, Continuous (loc v))
  (ρ : G →* (M ≃ₗ[R] M)) (hρ : Continuous (fun p : G × M => ρ p.1 p.2))

local instance : IsTopologicalAddGroup M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul R M := ⟨fun _ => continuous_of_discreteTopology⟩


variable (Z : ∀ v, Submodule R (Z1 R (L v) M (localAction R G M V L loc ρ v) (continuous_localAction R G M V L loc hloc ρ hρ v)))

def localMap : (∀ v, Z v) →ₗ[R] H2c R G M V L loc hloc ρ hρ :=
  (NewProof.ConeClass.cl R G M V L loc hloc ρ hρ).comp
    (allowed R G M V L loc hloc ρ hρ Z)

/-- The local signs are determined inside the cone. The negative of an
allowed class plus a coboundary is again an allowed cocycle. -/
theorem cone_correction
    (cobound : ∀ v t, zeroToZ1 R (L v) M (localAction R G M V L loc ρ v) (continuous_localAction R G M V L loc hloc ρ hρ v) t ∈ Z v)
    (z : CompactZ2 R G M V L loc hloc ρ hρ)
    (h : NewProof.ConeClass.cl R G M V L loc hloc ρ hρ z ∈ (localMap R G M V L loc hloc ρ hρ Z).range) :
    ∃ (f : C1 G M) (w : ∀ v, Z v),
      (∀ g u, z.val.1 (g,u) = ρ g (f u) - f (g*u) + f g) ∧
      ∀ v x, z.val.2 v x + (w v).val.val x = -f (loc v x) := by
  obtain ⟨k,hk⟩ := h
  let a := allowed R G M V L loc hloc ρ hρ Z k
  have hem : z - a ∈ (boundary R G M V L loc hloc ρ hρ).range := (Submodule.Quotient.eq _).mp hk.symm
  obtain ⟨⟨f,t⟩,he⟩ := hem
  have eq : z = boundary R G M V L loc hloc ρ hρ (f,t) + a := (eq_sub_iff_add_eq.mp he).symm
  let w : ∀ v, Z v := fun v =>
    ⟨zeroToZ1 R (L v) M (localAction R G M V L loc ρ v) (continuous_localAction R G M V L loc hloc ρ hρ v) (t v) - (k v).val,
      (Z v).sub_mem (cobound v (t v)) (k v).property⟩
  refine ⟨f,w,?_,?_⟩
  · intro g u
    rw [eq]
    exact add_zero _
  · intro v x
    rw [eq]
    change -f (loc v x) - (ρ (loc v x) (t v) - t v) + (k v).val.val x +
      ((ρ (loc v x) (t v) - t v) - (k v).val.val x) = -f (loc v x)
    abel

#print axioms cone_correction
end NewProof.Selmer
