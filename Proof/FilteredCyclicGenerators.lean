module
public import Mathlib

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

@[expose] public section


/-! A fixed element generates densely when suitable powers give every
digit in the filtration of actual open subgroups. -/

namespace LiftingAudit

open Filter Set
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem topologicalClosure_zpowers_eq_top_of_digits
    (B : ℕ → Subgroup G) (a : G)
    (hbasis : (𝓝 (1 : G)).HasBasis (fun _ : ℕ => True) fun n => (B n : Set G))
    (hzero : B 0 = ⊤)
    (hdigit : ∀ n g, g ∈ B n → ∃ k : ℤ, g / a ^ k ∈ B (n + 1)) :
    (Subgroup.zpowers a).topologicalClosure = ⊤ := by
  let N := Subgroup.zpowers a
  have approximate (n : ℕ) (g : G) : ∃ x ∈ N, g / x ∈ B n := by
    induction n with
    | zero => exact ⟨1, N.one_mem, hzero.symm ▸ Subgroup.mem_top _⟩
    | succ n ih =>
      obtain ⟨x, hx, hgx⟩ := ih
      obtain ⟨k, hk⟩ := hdigit n (g / x) hgx
      refine ⟨a ^ k * x, N.mul_mem (N.zpow_mem (Subgroup.mem_zpowers a) k) hx, ?_⟩
      simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc] using hk
  apply eq_top_iff.mpr
  intro g _
  change g ∈ closure (N : Set G)
  refine mem_closure_iff_nhds_one.mpr fun U hU => ?_
  obtain ⟨n, _, hsub⟩ := hbasis.mem_iff.mp hU
  obtain ⟨x, hx, hgx⟩ := approximate n g
  refine ⟨x, hx, hsub ?_⟩
  change x / g ∈ B n
  simpa only [inv_div] using (B n).inv_mem hgx

#print axioms topologicalClosure_zpowers_eq_top_of_digits

end LiftingAudit
