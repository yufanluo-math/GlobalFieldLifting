module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalArithmetic
public import GroundTheory.LocalFields.MaximalUnramified

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Arithmetic Frobenius, density, and all finite degree coordinates
for the inertia group of the actual nonarchimedean local field. -/
noncomputable section
namespace NewProof.Local
open NumberField IsDedekindDomain GroundTheory.LocalField GroundTheory.LocalField.Abstract

theorem unramified_of_degree {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (D : G →* Multiplicative ℤ̂) (hc : Continuous D)
    (φ : G) (he : D φ = Multiplicative.ofAdd 1) : Unramified D.ker φ := by
  constructor
  · let H := Subgroup.closure (insert φ (D.ker : Set G))
    let C := H.topologicalClosure
    have incl : insert φ (D.ker : Set G) ⊆ (C : Set G) :=
      Set.Subset.trans Subgroup.subset_closure H.le_topologicalClosure
    have hφ : φ ∈ C := incl (Set.mem_insert φ _)
    have hker : D.ker ≤ C := fun x hx => incl (Set.mem_insert_of_mem _ hx)
    have hclosed : IsClosed (D '' (C : Set G)) :=
      ((H.isClosed_topologicalClosure.isCompact).image hc).isClosed
    have him : (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℤ̂)) : Set (Multiplicative ℤ̂)) ⊆
        D '' (C : Set G) := by
      intro y hy
      obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact ⟨φ^n, C.zpow_mem hφ n, by rw [map_zpow,he]⟩
    apply top_unique
    intro g _
    obtain ⟨x,hx,heq⟩ := closure_minimal him hclosed (dense_zpowers_ofAdd_one (D g))
    have hg : g * x⁻¹ ∈ D.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]
    exact (inv_mul_cancel_right g x) ▸ C.mul_mem (hker hg) hx
  · intro m hm
    let e : ℤ̂ →+* ZMod m := ProfiniteInteger.proj ⟨m,hm⟩
    let ν := e.toAddMonoidHom.toMultiplicative.comp D
    have hν : IsLocallyConstant (ν : G → Multiplicative (ZMod m)) := by
      let : NeZero m := ⟨hm.ne'⟩
      exact ((IsLocallyConstant.of_discrete (id : ZMod m → ZMod m)).comp_continuous
        ((ProfiniteInteger.continuous_proj ⟨m,hm⟩).comp (continuous_toAdd.comp hc))).comp
          Multiplicative.ofAdd
    refine ⟨ν,hν,?_,?_⟩
    · intro g hg
      change D g = 1 at hg
      change ν g = 1
      rw [show ν g = e.toAddMonoidHom.toMultiplicative (D g) from rfl,hg,map_one]
    · change Multiplicative.ofAdd (e (Multiplicative.toAdd (D φ))) = _
      rw [he]
      exact congrArg Multiplicative.ofAdd (map_one e)

variable {K : Type} [Field K] [NumberField K]

def finDegree (v : FinPlace K) : FinGroup v →* Multiplicative ℤ̂ :=
  unramifiedDegree (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K))

abbrev finInertia (v : FinPlace K) := (finDegree v).ker

theorem fin_unramified (v : FinPlace K) : ∃ φ, Unramified (finInertia v) φ := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  let : IsSepClosure (v.adicCompletion K) (AlgebraicClosure (v.adicCompletion K)) :=
    IsSepClosure.of_isAlgClosure_of_perfectField _ _
  obtain ⟨hc,hs,_⟩ := unramifiedDegree_spec (K := v.adicCompletion K)
    (Ω := AlgebraicClosure (v.adicCompletion K))
  obtain ⟨φ,he⟩ := hs (Multiplicative.ofAdd 1)
  exact ⟨φ, unramified_of_degree (finDegree v) hc φ he⟩

#print axioms fin_unramified

end NewProof.Local
