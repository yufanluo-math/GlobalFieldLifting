module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalTameDense

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Being a topological generator modulo a fixed normal subgroup is
a closed condition in a profinite group. It can be checked in all
finite quotients killing the normal subgroup. -/
noncomputable section
namespace NewProof.Local
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {W I : Subgroup G} [W.Normal]
local notation "π" => QuotientGroup.mk' W

theorem closed_generator [TotallyDisconnectedSpace G] (W I : Subgroup G) [W.Normal] :
    IsClosed {τ : G | ∀ g ∈ I, QuotientGroup.mk' W g ∈
      closure (Set.range (fun n : ℤ => (QuotientGroup.mk' W τ)^n))} := by
  apply isClosed_of_closure_subset
  intro x hx g hg
  rw [mem_closure_iff]
  intro S hS h1
  let f := QuotientGroup.mk' W
  have hf : Continuous f := QuotientGroup.continuous_mk
  obtain ⟨N,hN,ho,hp,hs⟩ := TameWords.small_open W
    ((hS.preimage hf).preimage (show Continuous (fun y : G => g*y)
      from continuous_const.mul continuous_id)) (show f (g*1) ∈ S by rwa [mul_one])
  let A := QuotientGroup.mk' N
  have ha : IsLocallyConstant A := TameWords.lc_quotient ho
  obtain ⟨t,ht,htg⟩ := mem_closure_iff.mp hx (A ⁻¹' {A x}) (ha.isOpen_fiber _) rfl
  have ht' : A t = A x := ht
  have hv : IsOpen (f '' (A ⁻¹' {A g})) := QuotientGroup.isOpenMap_coe _ (ha.isOpen_fiber _)
  obtain ⟨_,⟨z,hz,he⟩,n,rfl⟩ := mem_closure_iff.mp (htg g hg) _ hv ⟨g,rfl,rfl⟩
  have he' : A z = A (t^n) := by
    apply TameWords.equal_of_ker (f:=f)
    · rw [QuotientGroup.ker_mk',QuotientGroup.ker_mk']; exact hp
    · rw [map_zpow]; exact he
  have hx' : A g = A (x^n) := by
    rw [map_zpow,← ht',← map_zpow,← he']
    exact (show A z = A g from hz).symm
  obtain ⟨y,hy,heq⟩ := hs _ (QuotientGroup.eq.mp hx')
  refine ⟨(f x)^n,?_,n,rfl⟩
  change f (g*y) ∈ S at hy
  change f (g⁻¹*x^n) = f y at heq
  rwa [map_mul,← heq,← map_mul,mul_inv_cancel_left,map_zpow] at hy

theorem inertia_dense (hw : W ≤ I) (hc : IsClosed (I:Set G)) (hwc : IsClosed (W:Set G))
    {τ : G} (ht : τ ∈ I)
    (hg : ∀ g ∈ I, π g ∈ closure (Set.range (fun n : ℤ => (π τ)^n))) :
    (Subgroup.closure (insert τ (W:Set G))).topologicalClosure = I := by
  let L := (Subgroup.closure (insert τ (W:Set G))).topologicalClosure
  have hle : insert τ (W:Set G) ⊆ (L:Set G) :=
    Set.Subset.trans Subgroup.subset_closure (Subgroup.le_topologicalClosure _)
  have ht' : τ ∈ L := hle (Set.mem_insert _ _)
  have hw' : W ≤ L := fun _ h => hle (Set.mem_insert_of_mem _ h)
  refine le_antisymm (Subgroup.topologicalClosure_minimal _ ?_ hc) ?_
  · rw [Subgroup.closure_le]
    exact Set.insert_subset ht hw
  let : IsClosed (W:Set G) := hwc
  have hcL : IsClosed (L:Set G) := Subgroup.isClosed_topologicalClosure _
  have hci : IsClosed (π '' (L:Set G)) :=
    (hcL.isCompact.image (show Continuous π from QuotientGroup.continuous_mk)).isClosed
  have hp : Set.range (fun n : ℤ => (π τ)^n) ⊆ π '' (L:Set G) := by
    rintro _ ⟨n,rfl⟩
    exact ⟨τ^n,L.zpow_mem ht' n,map_zpow _ _ _⟩
  intro g h
  obtain ⟨x,hx,hxg⟩ := closure_minimal hp hci (hg g h)
  have hg' := hw' (QuotientGroup.eq.mp hxg)
  exact (mul_inv_cancel_left x g) ▸ L.mul_mem hx hg'

end NewProof.Local
