module

public import Unconditional.TsenBase
public import Unconditional.TsenFinite

@[expose] public section


/-! Restriction to the geometric group, with the Krull topology. -/
noncomputable section
namespace GlobalProof.FF.Tsen
open GroundTheory.FunctionField IntermediateField GlobalProof.FF.Brauer
open Filter Topology
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 105000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

theorem continuous_to_base (H : Subgroup Γ) (B : IntermediateField K Ω)
    (r : H →* Gal(Ω/B)) (hr : ∀ g : H, ∀ x, r g x = g.val x) :
    Continuous r := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hU
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨D,fd,hD⟩ := hU
  let b := Module.finBasis B D
  have ev : ∀ᶠ σ : H in 𝓝 1, ∀ i, r σ (b i : Ω) = (b i : Ω) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [((gal_eval_lc K (b i : Ω)).comp_continuous
      (show Continuous H.subtype from continuous_subtype_val)).eventually_eq 1] with σ hσ
    exact (hr σ _).trans hσ
  filter_upwards [ev] with σ hσ
  apply hD
  rw [SetLike.mem_coe,IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have eq : y = ∑ i, b.repr ⟨y,hy⟩ i • (b i : Ω) := by
    have h := congrArg D.val (b.sum_repr ⟨y,hy⟩)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  rw [eq,map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,hσ])

variable (k K : Type) [Field k] [Field K] [Algebra k K]
local notation "C" => algebraicClosure k (AlgebraicClosure K)
local notation "B" => IntermediateField.adjoin K (C : Set (AlgebraicClosure K))

theorem to_geo :
    ∃ r : geometric k K →* Gal(AlgebraicClosure K/B), Continuous r ∧
      ∀ g : geometric k K, ∀ x, r g x = g.val x := by
  have h (g : geometric k K) : g.val ∈ (B).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact g.property _ (mem_algebraicClosure_iff.mp hx)
    | algebraMap x => exact g.val.commutes _
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | mul x y _ _ hx hy => rw [map_mul,hx,hy]
    | inv x _ hx => rw [map_inv₀,hx]
  let r := (fixingSubgroupEquiv B).toMonoidHom.comp
    ((geometric k K).subtype.codRestrict (B).fixingSubgroup h)
  have hr (g : geometric k K) (x) : r g x = g.val x := rfl
  exact ⟨r,continuous_to_base _ _ _ hr,hr⟩

theorem sep_in_tower {F : Type} [Field F] (D : IntermediateField F (AlgebraicClosure F))
    [Algebra.IsSeparable F D] (E : IntermediateField D (AlgebraicClosure F))
    [Algebra.IsSeparable D E] {x} (hx : x ∈ E) : IsSeparable F x := by
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable F
    (isSeparable_of_mem_isSeparable D (AlgebraicClosure F) hx)

#print axioms to_geo
end GlobalProof.FF.Tsen
end
