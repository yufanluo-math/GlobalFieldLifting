module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactDetOneAdicTopology
public import PadicPrincipalUnitGenerator

@[expose] public section


/-! Finite topological generation of the actual compact joint image
with finite external coordinates and a p-adic cyclotomic coordinate. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable (p : ℕ) [Fact p.Prime]
  {D k ι : Type*} [Group D] [CommRing k] [Fintype ι] [DecidableEq ι]

local notation "P" => ℤ_[p]
local notation "X" => D × Pˣ
local notation "Y" => D × (PrincipalAdicQuotient (p : P) 2)ˣ

abbrev cyclotomicJointLevel : X →* Y :=
  (MonoidHom.id D).prodMap (principalUnitLevel (R := P) p 2)

local notation "η" => cyclotomicJointLevel (D := D) p

abbrev compactCyclotomicKernel (J : Subgroup (GL ι k × (D × ℤ_[p]ˣ))) :
    Subgroup (D × ℤ_[p]ˣ) :=
  compactExternalKernel J (cyclotomicJointLevel (D := D) p)

variable (J : Subgroup (GL ι k × (D × ℤ_[p]ˣ)))

local notation "U" => compactCyclotomicKernel p J

private theorem jointKernel_fst_one (u : U) : u.val.1 = 1 :=
  congrArg Prod.fst (show η u.val = 1 from u.prop.2)

private def jointKernelCyclotomic : U →* Pˣ :=
  (MonoidHom.snd D Pˣ).comp (U).subtype

private theorem jointKernelCyclotomic_injective : Function.Injective (jointKernelCyclotomic p J) := by
  intro u v h
  exact Subtype.ext (Prod.ext ((jointKernel_fst_one p J u).trans (jointKernel_fst_one p J v).symm) h)

variable [TopologicalSpace D] [IsTopologicalGroup D]

theorem compactExternalKernel_exists_finite_topological_generators :
    ∃ I : Finset U, (Subgroup.closure (I : Set U)).topologicalClosure = ⊤ := by
  classical
  let f := jointKernelCyclotomic p J
  let E := MonoidHom.ofInjective (f := f) (jointKernelCyclotomic_injective p J)
  have hE : Continuous E.symm := by
    apply continuous_induced_rng.mpr
    have hh (a : f.range) : (E.symm a).val = (1, a.val) := by
      refine Prod.ext (jointKernel_fst_one p J _) ?_
      exact congrArg Subtype.val (E.apply_symm_apply a)
    exact (continuous_const.prodMk continuous_subtype_val).congr fun a => (hh a).symm
  have hr : f.range ≤ (principalUnitLevel (R := P) p 2).ker := by
    rintro _ ⟨u, rfl⟩
    exact congrArg Prod.snd (show η u.val = 1 from u.prop.2)
  obtain ⟨a, ha⟩ := padicPrincipalUnit_exists_generator p f.range hr
  have ha' : (Subgroup.closure (({a} : Finset f.range) : Set f.range)).topologicalClosure = ⊤ := by
    rwa [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure]
  exact exists_finite_topological_generators_of_continuous_surjective E.symm.toMonoidHom
    hE E.symm.surjective {a} ha'

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [TopologicalSpace O] [IsTopologicalRing O] [Finite (IsLocalRing.ResidueField O)]
  [Finite D]

local notation "level" => principalAdicMk (p : O) 2
theorem compactArithmeticJoint_exists_finite_topological_generators
    (red : O →+* k) (δ : (D × ℤ_[p]ˣ) →* Oˣ)
    (hp : (p : O) ≠ 0) (hres : (p : O) ∈ IsLocalRing.maximalIdeal O)
    (h : IsAdic (IsLocalRing.maximalIdeal O)) (i₀ : ι)
    (small : PrincipalAdicQuotient (p : O) 2 →+* k) (hred : red = small.comp level)
    (hδ : (η).ker ≤ δ.ker) :
    ∃ I : Finset (compactMatrixPullback red δ J),
      (Subgroup.closure (I : Set (compactMatrixPullback red δ J))).topologicalClosure = ⊤ := by
  obtain ⟨s, hs⟩ := deepDetOne_exists_finite_topological_generators_dvr p hp hres h i₀
  obtain ⟨t, ht⟩ := compactExternalKernel_exists_finite_topological_generators p J
  let : Finite (PrincipalAdicQuotient (p : P) 2) :=
    IsLocalRing.finite_quotient_iff.mpr ⟨2, by rw [principalAdicIdeal, PadicInt.maximalIdeal_eq_span_p]⟩
  let : Finite (PrincipalAdicQuotient (p : O) 2) := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨e, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (s := principalAdicIdeal (p : O)) (Ideal.span_singleton_eq_bot.not.mpr hp) hπ
    rw [← Ideal.span_singleton_pow, ← hπ.maximalIdeal_eq] at he
    exact IsLocalRing.finite_quotient_iff.mpr ⟨e * 2, by rw [he, pow_mul]⟩
  exact exists_finite_topological_generators_of_compactMatrixKernel red δ J level η small hred hδ
    s t hs ht

#print axioms compactExternalKernel_exists_finite_topological_generators
#print axioms compactArithmeticJoint_exists_finite_topological_generators

end LiftingAudit
