module

public import Unconditional.BrauerGeoInput
public import Unconditional.BrauerExtend
public import Unconditional.BrauerConstantCharacter
public import GlobalProof.LocalClosure

@[expose] public section


/-! Extending the geometric trivialization to a finite constant level.
The finite set controlling the failure of a cochain identity comes
from compactness, and is contained in one finite field. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Normalize Filter Topology
set_option maxRecDepth 7500
set_option maxHeartbeats 780000
set_option Elab.async false
variable (k K : Type) [Field k] [Field K] [Algebra k K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)

theorem geometric_closed : IsClosed (geometric k K : Set Γ) := by
  let s (x : {y : Ω // IsAlgebraic k y}) := {g : Γ | g x.val = x.val}
  have he : (geometric k K : Set Γ) = ⋂ x, s x := by
    ext g
    rw [Set.mem_iInter]
    exact ⟨fun h x => h x.val x.property,fun h x hx => h ⟨x,hx⟩⟩
  rw [he]
  exact isClosed_iInter fun x => (gal_eval_lc K x.val).isClosed_fiber x.val

theorem finite_test (U : Set (Γ × Γ)) (ho : IsOpen U)
    (hg : ∀ g h : geometric k K, (g.val,h.val) ∈ U) :
    ∃ s : Finset {x : Ω // IsAlgebraic k x}, ∀ g h : Γ,
      (∀ x ∈ s, g x.val = x.val) → (∀ x ∈ s, h x.val = x.val) → (g,h) ∈ U := by
  classical
  letI : CompactSpace Γ := ag_compact K
  by_contra! hn
  let C (x : {x : Ω // IsAlgebraic k x}) :=
    {p : Γ × Γ | p.1 x.val = x.val} ∩ {p : Γ × Γ | p.2 x.val = x.val}
  have hC (x) : IsClosed (C x) :=
    (((gal_eval_lc K x.val).comp_continuous continuous_fst).isClosed_fiber x.val).inter
      (((gal_eval_lc K x.val).comp_continuous continuous_snd).isClosed_fiber x.val)
  have hp (s : Finset {x : Ω // IsAlgebraic k x}) : (Uᶜ ∩ ⋂ x ∈ s, C x).Nonempty := by
    obtain ⟨g,h,hg',hh',hu⟩ := hn s
    exact ⟨(g,h),hu,Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx =>
      ⟨hg' x hx,hh' x hx⟩⟩
  obtain ⟨⟨g,h⟩,hu,he⟩ := ho.isClosed_compl.isCompact.inter_iInter_nonempty C hC hp
  exact hu (hg ⟨g,fun x hx => (Set.mem_iInter.mp he ⟨x,hx⟩).1⟩
    ⟨h,fun x hx => (Set.mem_iInter.mp he ⟨x,hx⟩).2⟩)

variable [Finite k] [GroundTheory.FunctionField.IsFunctionField k K]

theorem fixes_finite (s : Finset {x : Ω // IsAlgebraic k x}) :
    ∃ (m : ℕ) (_ : NeZero m), ∀ g : Γ, (constant_character k K m).choose g = 1 →
      ∀ x ∈ s, g x.val = x.val := by
  classical
  let S := Subtype.val '' (s : Set {x : Ω // IsAlgebraic k x})
  let E := IntermediateField.adjoin k S
  let : Finite S := (s.finite_toSet.image Subtype.val).to_subtype
  let : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin (by
    rintro x ⟨y,_,rfl⟩
    exact y.property.isIntegral)
  let : Finite E := Module.finite_of_finite k
  let : Fintype k := Fintype.ofFinite _
  let : Fintype E := Fintype.ofFinite _
  let m := Module.finrank k E
  let : NeZero m := ⟨(Module.finrank_pos (R:=k) (M:=E)).ne'⟩
  have card : Fintype.card E = Nat.card k ^ m := by
    rw [Module.card_eq_pow_finrank (K:=k),Nat.card_eq_fintype_card]
  refine ⟨m,inferInstance,?_⟩
  intro g hg x hx
  let y : E := ⟨x.val,IntermediateField.subset_adjoin k S ⟨x,hx,rfl⟩⟩
  apply (constant_character k K m).choose_spec.2.2.2 g hg
  change (E.val y) ^ (Nat.card k ^ m) = E.val y
  rw [← card,← map_pow,FiniteField.pow_card]

#print axioms fixes_finite
end GlobalProof.FF.Brauer
end
