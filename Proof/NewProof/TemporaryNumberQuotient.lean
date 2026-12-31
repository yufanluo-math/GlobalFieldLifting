module

public import NewProof.TemporaryDescent
public import NewProof.SelmerPlaces

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The supported cochains are cochains on the actual Galois quotient

Use all embeddings in the cochain support test and one fixed embedding
per place in the normal-closure quotient. The two definitions give the
same descent condition. The proof also treats the infinite branches.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Local NumberField GroundTheory.ProfCoh
variable {G T : Type} [Group G]

def periods (f : G → T) : Subgroup G where
  carrier := {a | ∀ x y, f (x*a*y) = f (x*y)}
  one_mem' := by intro x y; rw [mul_one]
  mul_mem' := by
    intro a b ha hb x y
    rw [← mul_assoc x a b,hb,ha]
  inv_mem' := by
    intro a ha x y
    simpa only [inv_mul_cancel_right] using (ha (x*a⁻¹) y).symm

instance (f : G → T) : (periods f).Normal where
  conj_mem := by
    intro a ha g x y
    rw [show x*(g*a*g⁻¹)*y = x*g*a*(g⁻¹*y) by group,
      show f (x*g*a*(g⁻¹*y)) = f (x*g*(g⁻¹*y)) from ha _ _,
      mul_assoc,mul_inv_cancel_left]

theorem periods_closed [TopologicalSpace G] [IsTopologicalGroup G] {f : G → T}
    (hf : IsLocallyConstant f) : IsClosed (periods f : Set G) := by
  change IsClosed {a | ∀ x y, f (x*a*y) = f (x*y)}
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    (hf.isClosed_fiber (x*y |> f)).preimage ((continuous_const.mul continuous_id).mul continuous_const)

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (M : Orientation K) (j : ∀ v : FinPlace K, FinEmbedding Ω v)
    (l : ∀ w : InfinitePlace K, InfEmbedding Ω w) (S : Finset (Local.Place K))
local notation "Y" => Selmer.Number.places j l
local notation "X₀" => Orientation.sites M Ω

theorem kernel_periods {f : Gal(Ω/K) → T} (hf : IsLocallyConstant f)
    (hs : Supported₁ X₀ S f) : (Y).kernel S ≤ periods f := by
  apply (Y).minimal S (periods_closed hf)
  rintro (v|w) hv a ha x y
  · have h := hs (.finite v ((j v).comp y.toAlgHom) 0) hv _ ⟨a,ha,rfl⟩ (x*y)
    change f (x*y*decompHom _ ((j v).comp y.toAlgHom) a) = f (x*y) at h
    erw [decompHom_comp (j v) y a,
      show x*y*(y⁻¹*atFin (j v) a*y) = x*atFin (j v) a*y by group] at h
    exact h
  · have h := hs (.infinite w ((l w).comp y.toAlgHom)) hv _ ⟨a,rfl⟩ (x*y)
    change f (x*y*decompHom _ ((l w).comp y.toAlgHom) a) = f (x*y) at h
    erw [decompHom_comp (l w) y a,
      show x*y*(y⁻¹*atInf (l w) a*y) = x*atInf (l w) a*y by group] at h
    exact h

theorem number_quotient : ByInertia X₀ S ((Y).proj S) := by
  refine ⟨(Y).quotient S,QuotientGroup.isOpenMap_coe,?_,?_⟩
  · rintro (⟨v,i,z⟩|⟨w,i⟩) hr g hg
    · obtain ⟨a,ha,rfl⟩ := hg
      obtain ⟨u,rfl⟩ := exists_eq_comp_of_normal (j v) i
      have h : atFin ((j v).comp u.toAlgHom) a = u⁻¹ * atFin (j v) a * u :=
        decompHom_comp (j v) u a
      have e : (Y).proj S (atFin (j v) a) = 1 := (Y).kill S (.inl v) hr a ha
      rw [h,map_mul,map_mul,e,mul_one,map_inv,inv_mul_cancel]
    · obtain ⟨a,rfl⟩ := hg
      obtain ⟨u,rfl⟩ := exists_eq_comp_of_normal (l w) i
      have h : atInf ((l w).comp u.toAlgHom) a = u⁻¹ * atInf (l w) a * u :=
        decompHom_comp (l w) u a
      have e : (Y).proj S (atInf (l w) a) = 1 := (Y).kill S (.inr w) hr a (Subgroup.mem_top _)
      rw [h,map_mul,map_mul,e,mul_one,map_inv,inv_mul_cancel]
  · intro V f hf hs x y h
    have b : x⁻¹*y ∈ (Y).kernel S := QuotientGroup.eq.mp h
    have hp : ∀ a b, f (a*(x⁻¹*y)*b) = f (a*b) := kernel_periods M j l S hf hs b
    simpa only [mul_inv_cancel_left,mul_one] using (hp x 1).symm

#print axioms number_quotient
end NewProof.Temporary.PT
end
