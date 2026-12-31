module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Compactness.Compact

@[expose] public section


/-! Compactness turns pointwise simultaneous nonvanishing into one finite
family of tests and one adic depth, as used in root detection. -/

namespace LiftingAudit

open Set Topology

variable {R X J : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [T2Space R] [TopologicalSpace X]

private theorem exists_not_mem_adic_power (I : Ideal R) (hI : IsAdic I)
    {a : R} (ha : a ≠ 0) :
    ∃ m : ℕ, a ∉ I ^ m := by
  have hU : {a}ᶜ ∈ 𝓝 (0 : R) :=
    (isClosed_singleton : IsClosed ({a} : Set R)).isOpen_compl.mem_nhds
      (by simpa [eq_comm] using ha)
  obtain ⟨m, hm⟩ := (isAdic_iff.mp hI).2 _ hU
  exact ⟨m, fun h => (hm h) rfl⟩

theorem exists_finite_uniform_simultaneous_adic_tests
    (I : Ideal R) (hI : IsAdic I) {K : Set X} (hK : IsCompact K)
    (f g : J → X → R) (hf : ∀ j, Continuous (f j)) (hg : ∀ j, Continuous (g j))
    (hdet : ∀ x ∈ K, ∃ j, f j x ≠ 0 ∧ g j x ≠ 0) :
    ∃ (A : Finset J) (m : ℕ), ∀ x ∈ K,
      ∃ j ∈ A, f j x ∉ I ^ m ∧ g j x ∉ I ^ m := by
  classical
  let U (j : J × ℕ) := {x : X | f j.1 x ∉ I ^ j.2 ∧ g j.1 x ∉ I ^ j.2}
  have hopen (j : J × ℕ) : IsOpen (U j) := by
    have hcl : IsClosed ((I ^ j.2 : Ideal R) : Set R) :=
      (I ^ j.2).toAddSubgroup.isClosed_of_isOpen ((isAdic_iff.mp hI).1 j.2)
    exact (hcl.isOpen_compl.preimage (hf j.1)).inter (hcl.isOpen_compl.preimage (hg j.1))
  have hcover : K ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨j, hjf, hjg⟩ := hdet x hx
    obtain ⟨a, ha⟩ := exists_not_mem_adic_power I hI hjf
    obtain ⟨b, hb⟩ := exists_not_mem_adic_power I hI hjg
    exact mem_iUnion.mpr ⟨(j, max a b),
      fun h => ha (I.pow_le_pow_right (le_max_left _ _) h),
      fun h => hb (I.pow_le_pow_right (le_max_right _ _) h)⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover U hopen hcover
  refine ⟨T.image Prod.fst, T.sup Prod.snd, ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hT hx)
  obtain ⟨hmem, hxj⟩ := mem_iUnion.mp hj
  have hle : j.2 ≤ T.sup Prod.snd := Finset.le_sup hmem
  exact ⟨j.1, Finset.mem_image_of_mem _ hmem,
    fun h => hxj.1 (I.pow_le_pow_right hle h),
    fun h => hxj.2 (I.pow_le_pow_right hle h)⟩

#print axioms exists_finite_uniform_simultaneous_adic_tests

end LiftingAudit
