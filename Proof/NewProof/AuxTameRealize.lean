module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import Mathlib.RingTheory.LocalRing.Quotient
public import NewProof.LocalTame
public import NewProof.AuxTameAdic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The two marked generators and integral realization of a tame pair

The sole group-theoretic input is the standard presentation on finite quotients.
-/
noncomputable section
namespace NewProof.AuxTame
open Matrix Local IsLocalRing LiftingAudit

variable {I R G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Fintype I] [DecidableEq I] [CommRing R]
    {φ τ : G} {p q : ℕ}

def gen (φ τ : G) : Bool → G
  | false => φ
  | true => τ

theorem dense (u : PrimaryTame ⊥ φ τ p q) :
    (Subgroup.closure (Set.range (gen φ τ))).topologicalClosure = ⊤ := by
  apply top_unique
  rw [← u.dense]
  apply Subgroup.topologicalClosure_mono
  apply (Subgroup.closure_le _).mpr
  rintro g (rfl|rfl|hg)
  · exact Subgroup.subset_closure ⟨false,rfl⟩
  · exact Subgroup.subset_closure ⟨true,rfl⟩
  · exact (Subgroup.mem_bot.mp hg).symm ▸ (Subgroup.closure _).one_mem

theorem primary_quotient {P : Subgroup G} [P.Normal] (u : PrimaryTame P φ τ p q) :
    PrimaryTame ⊥ (QuotientGroup.mk' P φ) (QuotientGroup.mk' P τ) p q := by
  let v := QuotientGroup.mk' P
  have hv : Continuous v := (QuotientGroup.isQuotientMap_mk P).continuous
  have hp : P ≤ v.ker := fun g hg => MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff g).mpr hg)
  constructor
  · let L := Subgroup.closure (insert (v φ) (insert (v τ) ((⊥ : Subgroup (G ⧸ P)) : Set _)))
    have hle : Subgroup.closure (insert φ (insert τ (P:Set G))) ≤ L.topologicalClosure.comap v := by
      apply (Subgroup.closure_le _).mpr
      rintro g (rfl|rfl|hg)
      · exact L.le_topologicalClosure (Subgroup.subset_closure (Set.mem_insert _ _))
      · exact L.le_topologicalClosure (Subgroup.subset_closure (Set.mem_insert_of_mem _
          (Set.mem_insert _ _)))
      · change v g ∈ L.topologicalClosure
        rw [MonoidHom.mem_ker.mp (hp hg)]
        exact L.topologicalClosure.one_mem
    have hall := Subgroup.topologicalClosure_minimal _ hle
      (L.isClosed_topologicalClosure.preimage hv)
    rw [u.dense] at hall
    apply top_unique
    intro x _
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective P x
    exact hall (Subgroup.mem_top g)
  · rw [Subgroup.mem_bot,div_eq_one]
    exact u.rel v hp
  · intro E _ _ A ha _
    apply u.primary (A.comp v) (ha.comp_continuous hv)
    intro g hg
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (hp hg),map_one]
  · intro E _ _ F T ht hr
    obtain ⟨A,ha,hu,hf,hy⟩ := u.realize F T ht hr
    refine ⟨QuotientGroup.lift P A hu,?_,bot_le,hf,hy⟩
    let : TopologicalSpace E := ⊥
    let : DiscreteTopology E := ⟨rfl⟩
    rw [IsLocallyConstant.iff_continuous,(QuotientGroup.isQuotientMap_mk P).continuous_iff]
    exact ha.continuous

variable [IsDomain R] [IsDiscreteValuationRing R] [TopologicalSpace R]
    [Finite (ResidueField R)] {π : R} [IsAdicComplete (principalAdicIdeal π) R]

theorem integral_pair (u : PrimaryTame ⊥ φ τ p q)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hp : (p:R) ∈ maximalIdeal R)
    (F T : GL I R) (hf : GeneralLinearGroup.det F = 1) (ht : GeneralLinearGroup.det T = 1)
    (ht' : GeneralLinearGroup.map (residue R) T = 1)
    (hr : F*T*F⁻¹ = T^q) :
    ∃ σ : G →* GL I R, Continuous σ ∧ (∀ g, GeneralLinearGroup.det (σ g) = 1) ∧
      σ φ = F ∧ σ τ = T := by
  have hm : principalAdicIdeal π = maximalIdeal R := hπ.maximalIdeal_eq.symm
  have hi' : IsAdic (maximalIdeal R) := hm ▸ hi
  let : IsAdicComplete (maximalIdeal R) R := hm ▸
    (inferInstance : IsAdicComplete (principalAdicIdeal π) R)
  let : ∀ n, Finite (Graded.trunc (maximalIdeal R) n) :=
    fun n => finite_quotient_iff.mpr ⟨n,le_rfl⟩
  obtain ⟨A,ha,hu,hx,hy⟩ := u.realize (GeneralLinearGroup.map (residue R) F) 1
    ⟨0,one_pow _⟩ (by rw [mul_one,mul_inv_cancel,one_pow])
  obtain ⟨σ,hc,_,hF,hT,hd⟩ := u.integral hi' hp 1 ha hu hx.symm (ht'.trans hy.symm) hf ht hr
  exact ⟨σ,hc,fun g => (hd g).2,hF,hT⟩

#print axioms primary_quotient
#print axioms integral_pair
end NewProof.AuxTame
