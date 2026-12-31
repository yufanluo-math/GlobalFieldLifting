module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import Unconditional.ExtensionInertia

@[expose] public section


/-!
# Equality of ramification kernels

The open subgroup need not be normal. To obtain the inclusion from
below, conjugate each inertia subgroup before lifting it and pass to
the normal core of the image. Compactness makes this image closed.
-/
noncomputable section
namespace GlobalProof.FF.Extension
open scoped Pointwise
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500
set_option synthInstance.maxHeartbeats 135000
set_option Elab.async false

variable {K : Type} [Field K] (E : IntermediateField K (AlgebraicClosure K))
  {S : Finset (FinPrime K)} {T : Finset (FinPrime E)}
  {J : Subgroup ((places K).group S)}
  (ht : ∀ w, w ∈ T ↔ Above E S w)
  (cut : E.fixingSubgroup = J.comap ((places K).proj S))
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Λ" => Gal(AlgebraicClosure E/E)

include cut in
theorem over_range (g : Γ) : g ∈ (up E).range ↔ (places K).proj S g ∈ J := by
  rw [up_range,cut,Subgroup.mem_comap]

include ht cut in
theorem lower_kernel :
    (places K).kernel S ≤ ((places E).kernel T).map (up E) := by
  letI : CompactSpace Λ := ag_compact E
  let N := ((places E).kernel T).map (up E)
  have closed : IsClosed (N : Set Γ) :=
    ((show IsClosed ((places E).kernel T : Set Λ) from inferInstance).isCompact.image
      (up_continuous E)).isClosed
  apply Subgroup.topologicalClosure_minimal _ _ closed
  apply le_trans _ N.normalCore_le
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨v,hv,x,hx,rfl⟩ t
  let a := (base v).translate t
  let z := t * x.val * t⁻¹
  have he : t • (base v).w = a.w := rfl
  have hz : z ∈ imageI a := ⟨conj he x,(conj_inertia he x).mpr hx,rfl⟩
  have zero : (places K).proj S z = 1 := kill_any a hv z hz
  obtain ⟨g,hg⟩ := (over_range E cut z).mpr (zero.symm ▸ J.one_mem)
  have hg' : g ∈ imageI (liftPoint E a) := ((lift_link E a).image g).mp (hg.symm ▸ hz)
  have out : (liftPoint E a).v ∉ T := by
    intro h
    exact hv ((prime_above E S a).mp ((ht _).mp h))
  refine ⟨g,?_,hg⟩
  rw [← (places E).proj_ker]
  exact kill_any _ out g hg'

section
variable (F : Type) [Field F] [Finite F] [Infinite K] [Algebra (RatFunc F) E]
    [FunctionField F E]
include ht F

theorem upper_kernel :
    ((places E).kernel T).map (up E) ≤ (places K).kernel S := by
  apply Subgroup.map_le_iff_le_comap.mpr
  apply (places E).minimal T
  · exact (show IsClosed ((places K).kernel S : Set Γ) from inferInstance).preimage
      (up_continuous E)
  intro w hw g hg
  obtain ⟨a,link,he⟩ := point_below E F (base w)
  have out : a.v ∉ S := by
    intro h
    have ht' := (ht _).mpr ((prime_above E S a).mpr h)
    rw [he] at ht'
    exact hw ht'
  have hg' : up E g.val ∈ imageI a := (link.image g.val).mpr ⟨g,hg,rfl⟩
  rw [Subgroup.mem_comap,← (places K).proj_ker]
  exact kill_any a out _ hg'

include cut in
theorem kernel_eq (g : Λ) : (places K).proj S (up E g) = 1 ↔ (places E).proj T g = 1 := by
  rw [← MonoidHom.mem_ker,← MonoidHom.mem_ker,
    (places K).proj_ker,(places E).proj_ker,le_antisymm (lower_kernel E ht cut) (upper_kernel E ht F)]
  exact (up_injective E).mem_set_image

end
#print axioms kernel_eq
end GlobalProof.FF.Extension
end
