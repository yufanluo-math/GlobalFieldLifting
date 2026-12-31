module

public import Mathlib

@[expose] public section


/-! Actual continuous integral 1-cocycles over a commutative coefficient
ring. Divisibility on topological generators propagates to the whole
group. For compact Hausdorff torsion-free coefficient modules, division
by a nonzero scalar is continuous, by an actual closed embedding.
No continuity-of-division or all-elements divisibility premise is hidden. -/
noncomputable section
namespace ContinuousIntegralCocycles
open Topology
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable (R G M : Type*) [CommRing R] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [AddCommGroup M] [Module R M] [TopologicalSpace M]
variable [IsTopologicalAddGroup M] [ContinuousConstSMul R M]
variable (rho : G →* (M ≃ₗ[R] M))

def IsCocycle (f : G → M) : Prop := ∀ g h, f (g*h)=f g+rho g (f h)

def cocycles : Submodule R C(G,M) where
  carrier := {f | IsCocycle R G M rho f}
  zero_mem' := by intro g h; simp
  add_mem' {f k} hf hk := by
    intro g h
    change f (g*h)+k (g*h)=(f g+k g)+rho g (f h+k h)
    rw [hf,hk,map_add]
    abel
  smul_mem' a {f} hf := by
    intro g h
    change a • f (g*h)=a • f g+rho g (a • f h)
    rw [hf,smul_add,map_smul]

theorem cocycle_one (f : G → M) (hf : IsCocycle R G M rho f) : f 1=0 := by
  have h := hf 1 1
  rw [one_mul,map_one] at h
  change f 1=f 1+f 1 at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem cocycle_inverse (f : G → M) (hf : IsCocycle R G M rho f) (g : G) :
    f g⁻¹=-(rho g⁻¹ (f g)) := by
  have h := hf g⁻¹ g
  rw [inv_mul_cancel,cocycle_one R G M rho f hf] at h
  exact eq_neg_iff_add_eq_zero.mpr h.symm

def zeroSubgroup (f : G → M) (hf : IsCocycle R G M rho f) : Subgroup G where
  carrier := {g | f g=0}
  one_mem' := cocycle_one R G M rho f hf
  mul_mem' {g h} hg hh := by rw [Set.mem_ofPred_eq,hf,hg,hh,map_zero,add_zero]
  inv_mem' {g} hg := by rw [Set.mem_ofPred_eq,cocycle_inverse R G M rho f hf,hg,map_zero,neg_zero]

theorem zero_of_generators [T2Space M] (S : Set G)
    (hgen : (Subgroup.closure S).topologicalClosure=⊤)
    (f : C(G,M)) (hf : IsCocycle R G M rho f) (hS : ∀ g∈S, f g=0) : ∀ g, f g=0 := by
  have hle : Subgroup.closure S≤zeroSubgroup R G M rho f hf :=
    (Subgroup.closure_le _).mpr hS
  have hc : IsClosed (zeroSubgroup R G M rho f hf : Set G) :=
    isClosed_singleton.preimage f.continuous
  have hall : (⊤ : Subgroup G)≤zeroSubgroup R G M rho f hf := by
    rw [←hgen]
    exact Subgroup.topologicalClosure_minimal _ hle hc
  intro g
  exact hall (Subgroup.mem_top g)

theorem equal_of_generators [T2Space M] (S : Set G)
    (hgen : (Subgroup.closure S).topologicalClosure=⊤)
    (f k : cocycles R G M rho) (hS : ∀ g∈S, f.val g=k.val g) : f=k := by
  apply Subtype.ext
  ext g
  have hz := zero_of_generators R G M rho S hgen (f.val-k.val)
    ((cocycles R G M rho).sub_mem f.property k.property)
    (by intro h hh; change f.val h-k.val h=0; rw [hS h hh,sub_self]) g
  exact sub_eq_zero.mp hz

def boundary (hact : Continuous (fun q : G×M => rho q.1 q.2)) (v : M) : cocycles R G M rho :=
  ⟨⟨fun g => rho g v-v,(hact.comp (continuous_id.prodMk continuous_const)).sub continuous_const⟩,by
    intro g h
    change rho (g*h) v-v=(rho g v-v)+rho g (rho h v-v)
    rw [map_mul,map_sub]
    change rho g (rho h v)-v=(rho g v-v)+(rho g (rho h v)-rho g v)
    abel⟩

def divisibleSubgroup (a : R) (f : G → M) (hf : IsCocycle R G M rho f) : Subgroup G where
  carrier := {g | ∃ w : M, a • w=f g}
  one_mem' := ⟨0,by rw [smul_zero,cocycle_one R G M rho f hf]⟩
  mul_mem' {g h} hg hh := by
    obtain ⟨v,hv⟩ := hg
    obtain ⟨w,hw⟩ := hh
    refine ⟨v+rho g w,?_⟩
    rw [smul_add,←map_smul,hv,hw,hf]
  inv_mem' {g} hg := by
    obtain ⟨v,hv⟩ := hg
    refine ⟨-(rho g⁻¹ v),?_⟩
    rw [smul_neg,←map_smul,hv,cocycle_inverse R G M rho f hf]

theorem divisible_on_group [CompactSpace M] [T2Space M]
    (S : Set G) (hgen : (Subgroup.closure S).topologicalClosure=⊤)
    (a : R) (f : cocycles R G M rho) (hS : ∀ g∈S, ∃ w : M, a • w=f.val g) :
    ∀ g, ∃ w : M, a • w=f.val g := by
  have hle : Subgroup.closure S≤divisibleSubgroup R G M rho a f.val f.property :=
    (Subgroup.closure_le _).mpr hS
  have hc : IsClosed (divisibleSubgroup R G M rho a f.val f.property : Set G) := by
    change IsClosed (f.val ⁻¹' Set.range (fun w : M => a • w))
    exact (isCompact_range (continuous_const_smul a)).isClosed.preimage f.val.continuous
  have hall : (⊤ : Subgroup G)≤divisibleSubgroup R G M rho a f.val f.property := by
    rw [←hgen]
    exact Subgroup.topologicalClosure_minimal _ hle hc
  intro g
  exact hall (Subgroup.mem_top g)

section Divide
variable [CompactSpace M] [T2Space M] [IsDomain R] [Module.IsTorsionFree R M]
variable (a : R) (ha : a≠0) (f : cocycles R G M rho)
variable (hdiv : ∀ g, ∃ w : M, a • w=f.val g)

def dividedValue (g : G) : M := Classical.choose (hdiv g)
theorem dividedValue_spec (g : G) : a • dividedValue R G M rho a f hdiv g=f.val g :=
  Classical.choose_spec (hdiv g)

include ha in
theorem continuous_dividedValue : Continuous (dividedValue R G M rho a f hdiv) := by
  have he : IsClosedEmbedding (fun w : M => a • w) :=
    (continuous_const_smul a).isClosedEmbedding (smul_right_injective M ha)
  apply he.isEmbedding.isInducing.continuous_iff.mpr
  simpa only [Function.comp_def,dividedValue_spec] using f.val.continuous

def divided : cocycles R G M rho :=
  ⟨⟨dividedValue R G M rho a f hdiv,continuous_dividedValue R G M rho a ha f hdiv⟩,by
    intro g h
    apply smul_right_injective M ha
    change a • dividedValue R G M rho a f hdiv (g*h)=
      a • (dividedValue R G M rho a f hdiv g+rho g (dividedValue R G M rho a f hdiv h))
    rw [smul_add,←map_smul,dividedValue_spec,dividedValue_spec,dividedValue_spec]
    exact f.property g h⟩

theorem divided_spec (g : G) : a • (divided R G M rho a ha f hdiv).val g=f.val g :=
  dividedValue_spec R G M rho a f hdiv g

end Divide
#print axioms equal_of_generators
#print axioms boundary
#print axioms divisible_on_group
#print axioms continuous_dividedValue
#print axioms divided
end ContinuousIntegralCocycles
