module

public import Unconditional.ExtensionModel
public import GroundTheory.Brauer.BaseChangeRestriction

@[expose] public section


/-!
# Transport of absolute groups to a common algebraic closure
-/
noncomputable section
namespace GlobalProof.FF.Extension
open IntermediateField Filter
open scoped Topology
set_option maxHeartbeats 1350000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 125000
set_option Elab.async false

variable {K : Type} [Field K] (E : IntermediateField K (AlgebraicClosure K))
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Λ" => Gal(AlgebraicClosure E/E)

def bridge : AlgebraicClosure E ≃ₐ[E] Ω := by
  letI : IsAlgClosure E Ω := ⟨inferInstance,inferInstance⟩
  exact IsAlgClosure.equiv E _ _

def up : Λ →* Γ :=
  (AlgEquiv.restrictScalarsHom K).comp (bridge E).autCongr.toMonoidHom

theorem up_apply (g : Λ) (y : Ω) : up E g y = bridge E (g ((bridge E).symm y)) := rfl

theorem up_bridge (g : Λ) (y : AlgebraicClosure E) :
    up E g (bridge E y) = bridge E (g y) := by
  rw [up_apply,AlgEquiv.symm_apply_apply]

theorem up_injective : Function.Injective (up E) := by
  intro g h e
  ext x
  apply (bridge E).injective
  rw [← up_bridge,← up_bridge,e]

theorem up_range (g : Γ) : g ∈ (up E).range ↔ g ∈ E.fixingSubgroup := by
  constructor
  · rintro ⟨h,rfl⟩
    apply (IntermediateField.mem_fixingSubgroup_iff E _).mpr
    intro x hx
    have ex : bridge E (algebraMap E (AlgebraicClosure E) ⟨x,hx⟩) = x :=
      (bridge E).commutes _
    rw [← ex,up_bridge,h.commutes]
  · intro hg
    obtain ⟨h,he⟩ := (bridge E).autCongr.surjective (E.fixingSubgroupEquiv ⟨g,hg⟩)
    refine ⟨h,?_⟩
    change ((bridge E).autCongr h).restrictScalars K = g
    rw [he]
    rfl

theorem up_continuous : Continuous (up E) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro U hU
  rw [map_one,krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨D,fd,hD⟩ := hU
  let b := Module.finBasis K D
  have ev : ∀ᶠ g : Λ in 𝓝 1, ∀ i, up E g (b i : Ω) = (b i : Ω) := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(gal_eval_lc E ((bridge E).symm (b i))).eventually_eq 1] with g hg
    rw [up_apply,hg]
    exact (bridge E).apply_symm_apply _
  filter_upwards [ev] with g hg
  apply hD
  rw [SetLike.mem_coe,IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have eq : y = ∑ i, b.repr ⟨y,hy⟩ i • (b i : Ω) := by
    have h := congrArg D.val (b.sum_repr ⟨y,hy⟩)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  rw [eq,map_sum]
  simp only [map_smul,hg]

theorem cross {p : ℕ} (c : Cross K p) : Cross E p := by
  letI : CharP E (ringChar K) := charP_of_injective_ringHom
    (f := algebraMap K E) (algebraMap K E).injective _
  have e : ringChar E = ringChar K := ringChar.eq E (ringChar K)
  exact ⟨by rw [e]; exact c.pos,by rw [e]; exact c.ne⟩

#print axioms up_range
#print axioms up_continuous
end GlobalProof.FF.Extension
end
