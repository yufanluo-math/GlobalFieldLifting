module
public import Mathlib

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite

@[expose] public section


/-! Surjectivity of the power map on consecutive congruence quotients
lets finitely many representatives of the first quotient generate densely. -/

namespace LiftingAudit

open Filter Set
open scoped Topology

variable {G F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group F] [Finite F]

theorem exists_finite_topological_generators_of_power_layers
    (B : ℕ → Subgroup G) (first : G →* F) (p : ℕ)
    (hbasis : (𝓝 (1 : G)).HasBasis (fun _ : ℕ => True) fun n => (B n : Set G))
    (hzero : B 0 = ⊤) (hfirst : first.ker ≤ B 1)
    (hsucc : ∀ n (g : G), g ∈ B (n + 1) →
      ∃ x ∈ B n, g / x ^ p ∈ B (n + 2))
    (hpower : ∀ n (x y : G), x ∈ B n → y ∈ B n → x / y ∈ B (n + 1) →
      x ^ p / y ^ p ∈ B (n + 2))
    (hincl : ∀ n (x : G), x ∈ B n → x ^ p ∈ B (n + 1)) :
    ∃ I : Finset G, (Subgroup.closure (I : Set G)).topologicalClosure = ⊤ := by
  classical
  let pick (z : first.range) : G := Classical.choose z.prop
  have hpick (z : first.range) : first (pick z) = z.val := Classical.choose_spec z.prop
  let : Fintype first.range := Fintype.ofFinite _
  let I := Finset.univ.image pick
  let N := Subgroup.closure (I : Set G)
  have basisPower (n : ℕ) (x : G) : x ^ (p ^ n) ∈ B n := by
    induction n with
    | zero => rw [hzero]; exact Subgroup.mem_top _
    | succ n ih => rw [Nat.pow_succ, pow_mul]; exact hincl n _ ih
  have compare (n : ℕ) (x y : G) (h : first x = first y) :
      x ^ (p ^ n) / y ^ (p ^ n) ∈ B (n + 1) := by
    induction n with
    | zero =>
      simp only [Nat.pow_zero, pow_one]
      apply hfirst
      change first (x / y) = 1
      simp [map_div, h]
    | succ n ih =>
      rw [Nat.pow_succ, pow_mul, pow_mul]
      exact hpower n _ _ (basisPower n x) (basisPower n y) ih
  have represent (n : ℕ) (g : G) (hg : g ∈ B n) :
      ∃ x : G, g / x ^ (p ^ n) ∈ B (n + 1) := by
    induction n generalizing g with
    | zero => exact ⟨g, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha, hga⟩ := hsucc n g hg
      obtain ⟨x, hx⟩ := ih a ha
      refine ⟨x, ?_⟩
      rw [Nat.pow_succ, pow_mul]
      have hm := (B (n + 2)).mul_mem hga (hpower n a _ ha (basisPower n x) hx)
      simpa only [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left] using hm
  have approximate (n : ℕ) (g : G) : ∃ a ∈ N, g / a ∈ B n := by
    induction n with
    | zero => exact ⟨1, N.one_mem, by rw [hzero]; exact Subgroup.mem_top _⟩
    | succ n ih =>
      obtain ⟨a, ha, hga⟩ := ih
      obtain ⟨x, hx⟩ := represent n (g / a) hga
      let z : first.range := ⟨first x, x, rfl⟩
      let y := pick z
      have hyI : y ∈ I := Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩
      have hy : y ^ (p ^ n) ∈ N :=
        N.pow_mem (Subgroup.subset_closure (show y ∈ (I : Set G) from hyI)) _
      have hx' := compare n x y (hpick z).symm
      refine ⟨y ^ (p ^ n) * a, N.mul_mem hy ha, ?_⟩
      have hm := (B (n + 1)).mul_mem hx hx'
      simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hm
  refine ⟨I, eq_top_iff.mpr fun g _ => ?_⟩
  change g ∈ closure (N : Set G)
  apply mem_closure_iff_nhds_one.mpr
  intro U hU
  obtain ⟨n, _, hsub⟩ := hbasis.mem_iff.mp hU
  obtain ⟨a, ha, hga⟩ := approximate n g
  refine ⟨a, ha, hsub ?_⟩
  change a / g ∈ B n
  simpa only [inv_div] using (B n).inv_mem hga

#print axioms exists_finite_topological_generators_of_power_layers

end LiftingAudit
