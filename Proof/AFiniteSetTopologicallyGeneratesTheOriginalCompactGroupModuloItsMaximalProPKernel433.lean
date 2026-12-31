module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import OneFiniteSetOfLocalElementsGeneratesSimultaneouslyEveryFiniteProPReading433
public import GroundTheory.ProfiniteCohomology.OpenNormal

@[expose] public section

noncomputable section
namespace LiftingAudit
open Topology Filter
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option quotPrecheck false
variable (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    (p : ℕ) [Fact p.Prime]
local notation "chars" => {χ : H →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧ χ ≠ 1}
local notation "kernel" => originalKernelOfTheMaximalLocalProPQuotient433 H p
/-- The finite character-detecting set topologically generates modulo the
actual intersection of all p-power open normal kernels. -/
theorem aFiniteSetTopologicallyGeneratesTheOriginalCompactGroupModuloItsMaximalProPKernel433
    [Finite (chars)] : ∃ S:Finset H, (Subgroup.closure ((S:Set H) ∪ (kernel:Set H))).topologicalClosure=⊤ := by
  classical
  obtain ⟨S,detect⟩ := oneFiniteSetOfLocalElementsGeneratesSimultaneouslyEveryFiniteProPReading433 H p
  let D := (Subgroup.closure ((S:Set H) ∪ (kernel:Set H))).topologicalClosure
  refine ⟨S,eq_top_iff.mpr ?_⟩
  intro h _
  let J := {N : Subgroup H // N.Normal ∧ IsOpen (N:Set H) ∧ ∃ j:ℕ,N.index=p^j}
  let (j:J) : j.val.Normal := j.property.1
  let Q (j:J) := H ⧸ j.val
  let q (j:J) : H →* Q j := QuotientGroup.mk' j.val
  have card (j:J) : ∃ k:ℕ, Nat.card (Q j)=p^k := by
    obtain ⟨k,eqn⟩ := j.property.2.2
    exact ⟨k,(Subgroup.index_eq_card (H:=j.val)).symm.trans eqn⟩
  let (j:J) : Finite (Q j) := Nat.finite_of_card_ne_zero ((card j).choose_spec.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  have pg (j:J) : IsPGroup p (Q j) := IsPGroup.iff_card.mpr (card j)
  have lc (j:J) : IsLocallyConstant (q j) := by
    let : DiscreteTopology (Q j) := QuotientGroup.discreteTopology j.property.2.1
    exact (IsLocallyConstant.iff_continuous _).2 (show Continuous (q j) from continuous_quotient_mk')
  let t (j:J) := {x : H | q j x=q j h}
  have closed (j:J) : IsClosed (t j) := (lc j).isClosed_fiber _
  have sub : Subgroup.closure (S:Set H) ≤ D :=
    (Subgroup.closure_mono Set.subset_union_left).trans (Subgroup.le_topologicalClosure _)
  have many (u:Finset J) : ((D:Set H) ∩ ⋂ j∈u,t j).Nonempty := by
    let P := (j:u) → Q j.val
    let f : H →* P := MonoidHom.pi (fun j:u => q j.val)
    have fp : IsPGroup p P := by
      apply IsPGroup.iff_card.mpr
      refine ⟨∑ j:u, (card j.val).choose,?_⟩
      rw [Nat.card_pi,Finset.prod_congr rfl (fun j _ => (card j.val).choose_spec),Finset.prod_pow_eq_pow_sum]
    have lf : IsLocallyConstant f := by
      apply (IsLocallyConstant.iff_eventually_eq _).2
      intro g
      filter_upwards [Filter.eventually_all.2 fun j:u => (IsLocallyConstant.iff_eventually_eq _).1 (lc j.val) g] with x hx
      exact funext hx
    have lr : IsLocallyConstant f.rangeRestrict := by
      apply (IsLocallyConstant.iff_eventually_eq _).2
      intro g
      exact ((IsLocallyConstant.iff_eventually_eq _).1 lf g).mono (fun x eq => Subtype.ext eq)
    obtain ⟨c,hc,he⟩ := (show f.rangeRestrict h ∈ (Subgroup.closure (S:Set H)).map f.rangeRestrict by
      rw [detect f.range f.rangeRestrict f.rangeRestrict_surjective lr (fp.to_subgroup f.range)]
      trivial)
    refine ⟨c,sub hc,Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr fun hj => ?_⟩
    exact congrFun (congrArg Subtype.val he) (⟨j,hj⟩:u)
  obtain ⟨c,dc,all⟩ := (show IsCompact (D:Set H) from (Subgroup.isClosed_topologicalClosure _).isCompact).inter_iInter_nonempty t closed many
  have kh : c⁻¹*h∈kernel := by
    apply Subgroup.mem_sInf.mpr
    intro N hn
    let : N.Normal := hn.1
    let j:J := ⟨N,hn⟩
    have e : q j c=q j h := Set.mem_iInter.mp all j
    have k : c⁻¹*h∈(q j).ker := by change q j (c⁻¹*h)=1; rw [map_mul,map_inv,e,inv_mul_cancel]
    exact (Iff.of_eq (congrArg (fun A : Subgroup H => c⁻¹*h∈A) (QuotientGroup.ker_mk' N))).mp k
  have kd : c⁻¹*h∈D := (Subgroup.le_topologicalClosure _) (Subgroup.subset_closure (Or.inr kh))
  simpa only [mul_inv_cancel_left] using D.mul_mem dc kd
#print axioms aFiniteSetTopologicallyGeneratesTheOriginalCompactGroupModuloItsMaximalProPKernel433
end LiftingAudit
