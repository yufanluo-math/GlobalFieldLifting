module
public import Mathlib
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalTame
public import NewProof.LocalUnramified
public import Mathlib.Topology.Algebra.ClopenNhdofOne

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Consequences of the tame presentation for finite quotients of a
stabilizer. The primary part of inertia is finite cyclic and normal in
each finite quotient where P acts trivially. -/
noncomputable section
namespace NewProof.Local
open Subgroup
variable {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group E] {p q : ℕ} {φ τ : G} {P H : Subgroup G}

theorem PrimaryTame.unramified (u : PrimaryTame P φ τ p q) :
    Unramified (Subgroup.closure (insert τ (P:Set G))) φ := by
  constructor
  · apply top_unique
    rw [← u.dense]
    apply topologicalClosure_mono
    apply Subgroup.closure_mono
    exact Set.insert_subset_insert Subgroup.subset_closure
  · intro m hm
    let : NeZero m := ⟨hm.ne'⟩
    obtain ⟨ν,hν,hP,hφ,hτ⟩ := u.realize (Multiplicative.ofAdd (1:ZMod m)) 1
      ⟨0,one_pow _⟩ (by simp)
    refine ⟨ν,hν,(Subgroup.closure_le _).mpr ?_,hφ⟩
    rintro x (rfl|hx)
    · exact MonoidHom.mem_ker.mpr hτ
    · exact hP hx

theorem PrimaryTame.normal (u : PrimaryTame P φ τ p q) [Finite E] (A : G →* E)
    (ha : IsLocallyConstant A) (hs : Function.Surjective A) (he : P ≤ A.ker) :
    (zpowers (A τ)).Normal := by
  let J := zpowers (A τ)
  let L := normalizer (J : Set E)
  have hφ : A φ ∈ L := by
    apply Subgroup.mem_normalizer_fintype
    intro y hy
    obtain ⟨r,rfl⟩ := Subgroup.mem_zpowers_iff.mp (show y ∈ zpowers (A τ) from hy)
    change MulAut.conj (A φ) ((A τ)^r) ∈ J
    rw [map_zpow,MulAut.conj_apply,u.rel A he]
    exact J.zpow_mem (J.pow_mem (Subgroup.mem_zpowers _) q) r
  have h : Subgroup.closure (insert φ (insert τ (P:Set G))) ≤ L.comap A := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl|rfl|hx)
    · exact hφ
    · exact Subgroup.le_normalizer (Subgroup.mem_zpowers _)
    · change A x ∈ L
      rw [MonoidHom.mem_ker.mp (he hx)]; exact L.one_mem
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  have hc : IsClosed (L.comap A : Set G) := (isClosed_discrete (L : Set E)).preimage ha.continuous
  have hall := Subgroup.topologicalClosure_minimal _ h hc
  rw [u.dense] at hall
  apply Subgroup.normalizer_eq_top_iff.mp
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := hs x
  exact hall (Subgroup.mem_top y)

theorem PrimaryTame.inertia (u : PrimaryTame P φ τ p q) [Finite E] (A : G →* E)
    (ha : IsLocallyConstant A) (he : P ≤ A.ker) :
    IsPGroup p (zpowers (A τ)) ∧
    Subgroup.closure (insert τ (P:Set G)) ≤ (zpowers (A τ)).comap A := by
  obtain ⟨d,hd⟩ := u.primary A ha he
  constructor
  · intro x
    refine ⟨d,Subtype.ext ?_⟩
    change x.val^(p^d) = 1
    obtain ⟨r,h⟩ := Subgroup.mem_zpowers_iff.mp x.property
    rw [← h,← zpow_natCast,← zpow_mul,mul_comm,zpow_mul,zpow_natCast,hd,one_zpow]
  · apply (Subgroup.closure_le _).mpr
    rintro x (rfl|hx)
    · exact Subgroup.mem_zpowers _
    · change A x ∈ zpowers (A τ)
      rw [MonoidHom.mem_ker.mp (he hx)]; exact one_mem _

/-- A locally constant representation on P factors through the image
of P in an open normal quotient of any intermediate subgroup H. -/
theorem open_kernel_in_stabilizer [CompactSpace G] [TotallyDisconnectedSpace G]
    (hPH : P ≤ H) (ρ : P →* E) (hc : IsLocallyConstant ρ) :
    ∃ N : Subgroup H, N.Normal ∧ IsOpen (N : Set H) ∧
      N.comap (Subgroup.inclusion hPH) ≤ ρ.ker := by
  have ho : IsOpen (ρ.ker : Set P) := hc ({1}:Set E)
  obtain ⟨V,hV,h⟩ := isOpen_induced_iff.mp ho
  have h1 : 1 ∈ V := show (1 : P) ∈ Subtype.val ⁻¹' V by rw [h]; exact one_mem _
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV h1
  let N := (U : Subgroup G).comap H.subtype
  refine ⟨N,inferInstance,U.toOpenSubgroup.isOpen.preimage continuous_subtype_val,?_⟩
  intro g hg
  change g ∈ (ρ.ker : Set P)
  rw [← h]
  exact hU hg

end NewProof.Local
