module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Order.Atoms.Finite

@[expose] public section

noncomputable section
namespace LiftingAudit
open Group
set_option Elab.async false
set_option maxHeartbeats 550000
variable {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
theorem finiteCharactersOfTheLocalResidualKernelDetectEveryMaximalSubgroupOfAPGroup433
    (hG : IsPGroup p G) (M : Subgroup G) (hM : IsCoatom M) :
    ∃ f:G →* Multiplicative (ZMod p), Function.Surjective f ∧ f.ker=M := by
  let : IsNilpotent G := hG.isNilpotent
  let : M.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom M (Group.normalizerCondition_of_isNilpotent (G:=G)) hM
  let Q := G ⧸ M
  let f : G →* Q := QuotientGroup.mk' M
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective M
  have hk : f.ker = M := QuotientGroup.ker_mk' M
  have hex : ∃ x : G, x ∉ M := by
    by_contra! h
    exact hM.1 (eq_top_iff.mpr (fun x _ => h x))
  obtain ⟨x, hx⟩ := hex
  have hxQ : f x ≠ 1 := by
    intro h
    apply hx
    rw [← hk, MonoidHom.mem_ker]
    exact h
  let : Nontrivial Q := ⟨⟨f x, 1, hxQ⟩⟩
  let : IsSimpleGroup Q := by
    constructor
    intro K _
    have hle : M ≤ K.comap f := QuotientGroup.le_comap_mk' M K
    rcases eq_or_lt_of_le hle with he | ht
    · left
      apply Subgroup.comap_injective hf
      change K.comap f=f.ker
      exact he.symm.trans hk.symm
    · right
      apply Subgroup.comap_injective hf
      rw [Subgroup.comap_top]
      exact hM.2 _ ht
  have hQ : IsPGroup p Q := hG.to_quotient M
  let : IsNilpotent Q := hQ.isNilpotent
  have hPrime : (Nat.card Q).Prime := IsSimpleGroup.prime_card
  obtain ⟨j, hj, hCard⟩ := hQ.nontrivial_iff_card.mp (inferInstance : Nontrivial Q)
  have pd : p ∣ Nat.card Q := hCard.symm ▸ dvd_pow_self p hj.ne'
  have size : Nat.card Q=p :=
    (((Nat.dvd_prime hPrime).mp pd).resolve_left (Fact.out : p.Prime).ne_one).symm
  have cyc : IsCyclic Q := isCyclic_of_prime_card (p:=p) size
  have e : Nonempty (Q ≃* Multiplicative (ZMod p)) := by
    rw [←size]
    exact ⟨(zmodCyclicMulEquiv cyc).symm⟩
  obtain ⟨iso⟩ := e
  refine ⟨iso.toMonoidHom.comp f,iso.surjective.comp hf,?_⟩
  ext g
  change iso (f g)=1 ↔ g∈M
  rw [←iso.map_one,iso.injective.eq_iff]
  exact Iff.of_eq (congrArg (fun N : Subgroup G => g∈N) hk)
#print axioms finiteCharactersOfTheLocalResidualKernelDetectEveryMaximalSubgroupOfAPGroup433
end LiftingAudit
