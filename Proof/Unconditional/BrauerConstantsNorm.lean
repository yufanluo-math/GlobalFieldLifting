module

public import Unconditional.BrauerConstantModel
public import Unconditional.BrauerBelow

@[expose] public section


/-! Restriction to the finite field of constants. A fixed constant is a norm
of a constant, even when the extension degree is divisible by the characteristic. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.FunctionField IntermediateField
set_option Elab.async false
set_option maxRecDepth 7800
set_option maxHeartbeats 990000
set_option synthInstance.maxHeartbeats 118000

variable {k K E : Type} [Field k] [Finite k] [Field K] [Algebra k K] [IsFunctionField k K]
  [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E] [IsFunctionField k E]
  {m : ℕ} [NeZero m]
local notation "G" => Gal(E/K)
local notation "C" => algebraicClosure k E

namespace ConstantExtension
variable (M : ConstantExtension k K m E)
include M

theorem constant_action :
    ∃ r : G →* Gal((algebraicClosure k E)/k),
      Function.Injective r ∧ ∀ g : G, ∀ x : C, (r g x : E) = g x := by
  let : Finite C := Module.finite_of_finite k
  let r : G →* Gal((algebraicClosure k E)/k) :=
    (AlgEquiv.restrictNormalHom (algebraicClosure k E)).comp (AlgEquiv.restrictScalarsHom k)
  have he (g : G) (x : C) : (r g x : E) = g x :=
    AlgEquiv.restrictNormal_commutes (g.restrictScalars k) (algebraicClosure k E) x
  refine ⟨r,?_,he⟩
  intro g h hg
  apply div_eq_one.mp
  apply M.faithful
  intro x hx
  have e : r (g/h) = 1 := by rw [map_div,hg,div_self']
  let y : C := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  exact (he (g/h) y).symm.trans (by rw [e]; rfl)

variable [FiniteDimensional K E] [IsGalois K E]

theorem constant_norm
    (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
    (x : E) (hne : x ≠ 0) (ha : IsAlgebraic k x) (hfix : ∀ g : G, g x = x) :
    ∃ u : E, u ≠ 0 ∧ IsAlgebraic k u ∧ (∏ g : G, g u) = x := by
  let : Finite C := Module.finite_of_finite k
  obtain ⟨r,hr,he⟩ := M.constant_action
  have base (z : E) (hz : IsAlgebraic k z) (hf : ∀ g : G, g z = z) :
      ∃ b : k, algebraMap k E b = z := by
    obtain ⟨a,ha'⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).mpr hf
    rw [← ha'] at hz
    obtain ⟨b,hb⟩ := full a ((isAlgebraic_algebraMap_iff (algebraMap K E).injective).mp hz)
    exact ⟨b,by rw [IsScalarTower.algebraMap_apply k K E,hb,ha']⟩
  have hF : fixedField r.range = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    have hf (g : G) : g (z : E) = (z : E) := by
      rw [← he,(mem_fixedField_iff r.range z).mp hz (r g) ⟨g,rfl⟩]
    obtain ⟨b,hb⟩ := base z (mem_algebraicClosure_iff.mp z.property) hf
    exact mem_bot.mpr ⟨b,Subtype.ext hb⟩
  have htop : r.range = ⊤ := by rw [← fixingSubgroup_fixedField r.range,hF,fixingSubgroup_bot]
  obtain ⟨a,ha'⟩ := base x ha hfix
  have an : a ≠ 0 := fun h => hne (by rw [← ha',h,map_zero])
  obtain ⟨y,hy⟩ := FiniteField.unitsMap_norm_surjective k C (Units.mk0 a an)
  have hy' : Algebra.norm k y.val = a := congrArg Units.val hy
  refine ⟨(y.val : E),(map_ne_zero (algebraicClosure k E).val).mpr y.ne_zero,
    mem_algebraicClosure_iff.mp y.val.property,?_⟩
  rw [← ha',← hy',IsScalarTower.algebraMap_apply k C E,Algebra.norm_eq_prod_automorphisms,map_prod]
  exact Fintype.prod_bijective r ⟨hr,MonoidHom.range_eq_top.mp htop⟩ _ _ (fun g => (he g y.val).symm)

#print axioms constant_norm
end ConstantExtension
end GlobalProof.FF.Brauer
end
