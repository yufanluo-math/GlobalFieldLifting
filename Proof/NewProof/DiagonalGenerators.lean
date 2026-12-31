module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.DiagonalTopology

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Finite topological generation

Lift the finite image of the principal special linear group at the second
level and include the diagonal markers. The graded commutator theorem then
identifies the intersection of the generated closed subgroup with the
special linear group.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix Graded IsLocalRing

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
    {t : R} {u : Rˣ} {B : Subgroup (GL n R)}

def TopGenerators (H : Subgroup (GL n R)) : Prop :=
  ∃ T : Set H, T.Finite ∧ (Subgroup.closure T).topologicalClosure = ⊤

omit [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] in
theorem marker_terms (hu : u.val = 1+t) (hB : ∀ i, marker i u ∈ B) :
    Diagonals (Ideal.span {t}) 1 B := by
  refine ⟨{t}, by rw [pow_one]; exact le_sup_left, ?_⟩
  rintro i x (rfl : x = t)
  refine ⟨Deep.single _ _ (by rw [pow_one]; exact Ideal.subset_span rfl), marker i u, hB i, ?_⟩
  rw [marker_val hu, add_sub_cancel_left, sub_self]
  exact Deep.zero

theorem ambient_of_second_level [IsLocalRing R] (i₀ : n) (hu : u.val = 1+t)
    (ht : t ∈ maximalIdeal R) (ha : IsAdic (Ideal.span {t}))
    (hc : IsClosed (B : Set (GL n R))) (hB : ∀ i, marker i u ∈ B)
    (hs : ∀ A ∈ principalSL t, ∃ D ∈ B ⊓ principalSL t, D⁻¹*A ∈ gamma (Ideal.span {t}) 2) :
    ambient t i₀ u ≤ B := by
  let I := Ideal.span {t}
  let D := B ⊓ principalSL t
  have hI : I ≤ maximalIdeal R := (Ideal.span_singleton_le_iff_mem _).mpr ht
  have hnd : B ≤ Subgroup.normalizer (D : Set (GL n R)) := by
    intro b hb
    apply Subgroup.mem_normalizer_iff.mpr
    have h₁ := Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hb)
    have h₂ : b ∈ Subgroup.normalizer (principalSL (n := n) t : Set (GL n R)) := by
      let := principalSL_normal (n := n) t
      rw [Subgroup.normalizer_eq_top]
      exact Subgroup.mem_top b
    exact fun a => and_congr (h₁ a) (Subgroup.mem_normalizer_iff.mp h₂ a)
  have hd : IsClosed (D : Set (GL n R)) := hc.inter (gamma_closed ha 1)
  have hcv : Covers I 1 B := (normalized_of_surj i₀ hI hs).mono inf_le_left
  have he : D = principalSL t :=
    normalized_closed i₀ ha hI inf_le_right hd hcv (marker_terms hu hB) hs hnd
  exact Subgroup.topologicalClosure_minimal _
    (sup_le ((show principalSL t ≤ D from he.ge).trans inf_le_left)
      (Subgroup.zpowers_le.mpr (hB i₀))) hc

theorem finite_generators [IsLocalRing R] (i₀ : n) (hu : u.val = 1+t)
    (ht : t ∈ maximalIdeal R) (ha : IsAdic (Ideal.span {t}))
    [Finite (R ⧸ (Ideal.span {t})^2)] : TopGenerators (ambient t i₀ u) := by
  classical
  let H := ambient t i₀ u
  let I := Ideal.span {t}
  let U := principalSL (n := n) t
  let p := GeneralLinearGroup.map (n := n) (Ideal.Quotient.mk (I^2))
  let q : U → GL n (R ⧸ I^2) := fun a => p a.val
  choose lift hlift using (fun y : Set.range q => y.prop)
  let l : Set.range q → H := fun y => ⟨(lift y).val, ambient_le t i₀ u (lift y).prop⟩
  let a : n → H := fun i => ⟨marker i u, marker_mem hu i₀ i⟩
  let T := Set.range l ∪ Set.range a
  let C := (Subgroup.closure T).topologicalClosure
  let B := C.map H.subtype
  have hc : IsClosed (B : Set (GL n R)) := by
    rw [show B = C.map H.subtype from rfl, Subgroup.coe_map]
    exact (ambient_closed t i₀ u).isClosedEmbedding_subtypeVal.isClosedMap _
      (Subgroup.isClosed_topologicalClosure (Subgroup.closure T))
  have hi : T ⊆ C := fun _ hy => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hy)
  have hB : ∀ i, marker i u ∈ B := fun i =>
    ⟨a i, hi (Or.inr (Set.mem_range_self i)), rfl⟩
  have hs (A : GL n R) (hA : A ∈ U) : ∃ D ∈ B ⊓ U, D⁻¹*A ∈ gamma I 2 := by
    let y := Set.rangeFactorization q ⟨A,hA⟩
    let D := (lift y).val
    have hD : D ∈ B := ⟨l y, hi (Or.inl (Set.mem_range_self y)), rfl⟩
    have he : p D = p A := hlift y
    refine ⟨D, ⟨hD,(lift y).prop⟩, ?_, ?_⟩
    · change p (D⁻¹*A) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    · exact (U.mul_mem (U.inv_mem (lift y).prop) hA).2
  have hHB : H ≤ B := ambient_of_second_level i₀ hu ht ha hc hB hs
  refine ⟨T, (Set.finite_range l).union (Set.finite_range a), (Subgroup.eq_top_iff' C).mpr ?_⟩
  intro x
  obtain ⟨z, hz, he⟩ := hHB x.prop
  exact (Subtype.ext he : z = x) ▸ hz

#print axioms finite_generators
end NewProof.Diagonal
