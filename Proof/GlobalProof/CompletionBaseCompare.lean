module

public import GlobalProof.CompletionBaseDense
public import GlobalProof.CompletionBaseZero
public import GlobalProof.CompactGalois
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section


/-!
# Extension from the decomposition group

Use the primitive element theorem on the maximal separable part of
each finite extension. The polynomial relation over the completion
transfers to the image of a primitive element, giving a local conjugator.
Agreement on purely inseparable powers suffices for all remaining
elements. Finally use compactness of the local absolute Galois group.
-/
noncomputable section
namespace GlobalProof.FF.CompletionBase
open IntermediateField
variable {K F L : Type} [Field K] [NontriviallyNormedField F] [NormedField L]
  [Algebra K F] [Algebra K L] [NormedAlgebra F L] [IsScalarTower K F L]
  [IsAlgClosure F L]
local notation "Ω" => AlgebraicClosure K

private theorem extend_finite (hd : DenseRange (algebraMap K F)) (B : Ω →ₐ[K] L)
    (d : Gal(AlgebraicClosure K/K)) (stable : ∀ x, ‖B (d x)‖ ≤ 1 ↔ ‖B x‖ ≤ 1)
    (s : Finset Ω) : ∃ g : Gal(L/F), ∀ x ∈ s, g (B x) = B (d x) := by
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let N := IntermediateField.adjoin K (s : Set Ω)
  let : Finite (s : Set Ω) := s.finite_toSet.to_subtype
  let : FiniteDimensional K N :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  let T := separableClosure K Ω
  let E := N ⊓ T
  obtain ⟨α,hα⟩ := Field.exists_primitive_element K E
  have hx := transfer_zero hd B d stable α.val _ (minpoly.aeval F (B α.val))
  obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (B α.val)) hx
  let j : E →ₐ[K] L := (g.restrictScalars K).toAlgHom.comp (B.comp E.val)
  let k : E →ₐ[K] L := B.comp (d.toAlgHom.comp E.val)
  have pair (y : E) : j y = k y := by
    have hy : y ∈ K⟮α⟯ := by rw [hα]; exact IntermediateField.mem_top
    induction hy using IntermediateField.adjoin_induction with
    | mem y h => obtain rfl : y = α := h; exact hg
    | algebraMap c => rw [j.commutes,k.commutes]
    | add x y _ _ ex ey => rw [map_add,map_add,ex,ey]
    | mul x y _ _ ex ey => rw [map_mul,map_mul,ex,ey]
    | inv x _ ex => rw [map_inv₀,map_inv₀,ex]
  refine ⟨g,fun x hx' => ?_⟩
  let q := ringExpChar T
  let : ExpChar L q := expChar_of_injective_ringHom
    (B.toRingHom.comp (algebraMap T Ω)).injective q
  obtain ⟨m,z,hz⟩ := IsPurelyInseparable.pow_mem T q x
  have hs : x ^ q ^ m ∈ T := by rw [← hz]; exact z.property
  let y : E := ⟨x ^ q ^ m,pow_mem (show x ∈ N from subset_adjoin K _ hx') _,hs⟩
  have hp : g (B (x ^ q ^ m)) = B (d (x ^ q ^ m)) := pair y
  simp only [map_pow] at hp
  exact (iterateFrobenius L q m).injective hp

theorem extend_of_dense [CompactSpace Gal(L/F)] (hd : DenseRange (algebraMap K F))
    (B : Ω →ₐ[K] L) (d : Gal(AlgebraicClosure K/K))
    (stable : ∀ x, ‖B (d x)‖ ≤ 1 ↔ ‖B x‖ ≤ 1) :
    ∃ g : Gal(L/F), ∀ x, g (B x) = B (d x) := by
  let C (x : Ω) := {g : Gal(L/F) | g (B x) = B (d x)}
  have hC (x : Ω) : IsClosed (C x) := (gal_eval_lc F (B x)).isClosed_fiber _
  have finite (s : Finset Ω) : (Set.univ ∩ ⋂ x ∈ s, C x).Nonempty := by
    obtain ⟨g,hg⟩ := extend_finite hd B d stable s
    exact ⟨g,Set.mem_univ _,Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => hg x hx⟩
  obtain ⟨g,_,he⟩ := isCompact_univ.inter_iInter_nonempty C hC finite
  exact ⟨g,fun x => Set.mem_iInter.mp he x⟩

#print axioms agree_of_dense
#print axioms extend_of_dense
end GlobalProof.FF.CompletionBase
end
