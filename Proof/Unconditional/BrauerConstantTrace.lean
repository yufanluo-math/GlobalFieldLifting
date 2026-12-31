module

public import Unconditional.BrauerConstantsNorm
public import GlobalProof.CGApproximation

@[expose] public section


/-! A trace with valuation one. Varying the constant multiplier and applying
linear independence of field embeddings avoids any tameness hypothesis. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.FunctionField IntermediateField IsLocalRing
open scoped Classical
set_option Elab.async false
set_option maxRecDepth 8500
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 118000

variable {k K E : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E] [IsFunctionField k E]
  [FiniteDimensional K E] [IsGalois K E]
local notation "G" => Gal(E/K)
local notation "C" => algebraicClosure k E

omit [Finite k] [IsGalois K E] in
private theorem fibre_uniformizer (K : Type) [Field K] [Algebra k K] [Algebra K E]
    [IsScalarTower k K E] [FiniteDimensional K E] (w : Place k E) :
    ∃ y : E, ∀ g : Gal(E/K), w.ord (g y) = 1 := by
  let F := Finset.univ.image (fun g : Gal(E/K) => turn g w)
  choose a ha using fun v : Place k E => v.exists_ord_eq_one
  obtain ⟨z,hz⟩ := Place.exists_approx_const F a 2
  refine ⟨z,fun g => ?_⟩
  rw [← ord_turn]
  let v := turn g w
  have hn : a v ≠ 0 := v.ne_zero_of_ord_ne_zero (by rw [ha]; decide)
  by_cases h : z - a v = 0
  · exact (congrArg v.ord (sub_eq_zero.mp h)).trans (ha v)
  have hlt := (v.valuation_le_exp_iff h (-2)).mp
    (hz v (Finset.mem_image_of_mem (fun g : Gal(E/K) => turn g w) (Finset.mem_univ g)))
  have ht := (v.ord_add_of_lt hn h (by rw [ha]; omega)).2
  rw [add_sub_cancel,ha] at ht
  exact ht

omit [Finite k] in
private theorem unit_order (w : Place k E) (b : w.ring)
    (hb : residue w.ring b ≠ 0) : (b : E) ≠ 0 ∧ w.ord b.val = 0 := by
  have hn : b.val ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h,map_zero])
  refine ⟨hn,le_antisymm (le_of_not_gt ?_) ((w.ord_nonneg_iff hn).mpr b.property)⟩
  intro h
  apply hb
  rw [residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
  exact (w.ord_pos_iff hn).mp h

namespace ConstantExtension
variable [IsFunctionField k K] {m : ℕ} [NeZero m] (M : ConstantExtension k K m E)
include M

theorem ord_one (w : Place k E) : ∃ x : K, w.ord (algebraMap K E x) = 1 := by
  obtain ⟨y,hy⟩ := fibre_uniformizer K w
  have hy' : w.ord y = 1 := hy 1
  have hn : y ≠ 0 := w.ne_zero_of_ord_ne_zero (by rw [hy']; decide)
  have hb (g : G) : g y / y ∈ w.ring := by
    have hg := (map_ne_zero g).mpr hn
    apply (w.ord_nonneg_iff (div_ne_zero hg hn)).mp
    rw [w.ord_div hg hn,hy,hy',sub_self]
  let b : G → w.ring := fun g => ⟨g y / y,hb g⟩
  obtain ⟨r,inj,he⟩ := M.constant_action
  let ρ : G → (C →* w.ResidueField) := fun g =>
    (w.algebraicClosureToResidueField.comp (r g).toAlgHom).toMonoidHom
  have hi : Function.Injective ρ := by
    intro g h hgh
    apply inj
    apply AlgEquiv.ext
    intro x
    have eq := congrArg (fun f : C →* w.ResidueField => f x) hgh
    exact w.algebraicClosureToResidueField_injective eq
  let c : G → w.ResidueField := fun g => residue w.ring (b g)
  have c1 : c 1 = 1 := by
    have h : b 1 = 1 := Subtype.ext (div_self hn)
    unfold c
    rw [h,map_one]
  have ind := (linearIndependent_monoidHom C w.ResidueField).comp ρ hi
  obtain ⟨z,hz⟩ : ∃ z : C, (∑ g : G, c g * ρ g z) ≠ 0 := by
    by_contra! h
    have hsum : (∑ g : G, c g • (ρ g : C → w.ResidueField)) = 0 := by
      funext z
      rw [Finset.sum_apply]
      exact h z
    exact one_ne_zero (c1.symm.trans ((Fintype.linearIndependent_iff.mp ind _ hsum) 1))
  let f : G → w.ring := fun g => ⟨(r g z).val,w.mem_ring_of_isAlgebraic
    (mem_algebraicClosure_iff.mp (r g z).property)⟩
  let B : w.ring := ∑ g : G, b g * f g
  obtain ⟨hB,hB'⟩ := unit_order w B (by
    unfold B
    rw [map_sum]
    simp only [map_mul]
    exact hz)
  let T := ∑ g : G, g (y * z.val)
  have e : T = y * B.val := by
    unfold T B
    rw [AddSubmonoidClass.coe_finsetSum,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro g _
    change g (y*z.val) = y * ((g y / y) * (r g z).val)
    rw [map_mul,he,← mul_assoc,mul_div_cancel₀ _ hn]
  have fixed (g : G) : g T = T := by
    unfold T
    rw [map_sum]
    exact Fintype.sum_bijective (fun h : G => g*h) (Group.mulLeft_bijective g) _ _ (fun _ => rfl)
  obtain ⟨x,hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed T).mpr fixed
  exact ⟨x,by rw [hx,e,w.ord_mul hn hB,hy',hB',add_zero]⟩

theorem ord_base [Infinite K] (w : Place k E) (x : K) :
    w.ord (algebraMap K E x) = (below K w).ord x :=
  preserve_order (below K w) w (algebraMap K E) (fun _ => Iff.rfl) (M.ord_one w) x

#print axioms ord_base
end ConstantExtension
end GlobalProof.FF.Brauer
end
