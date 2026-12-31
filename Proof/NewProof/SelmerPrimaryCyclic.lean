module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.SelmerPrimaryStage

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Images of inertia in finite tame quotients
-/
noncomputable section
namespace NewProof.Selmer.Primary
open Local
set_option maxHeartbeats 180000
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {I : Subgroup G} {φ τ : G} {q p : ℕ} (D : Local.Presentation I φ τ q)
variable {E : Type} [Group E] (A : G →* E) (ha : IsLocallyConstant A)
  (hw : D.W ≤ A.ker)

omit [IsTopologicalGroup G] in
lemma swap (x : E) (k : ℤ) (n : ℕ) : (x^k)^n = (x^n)^k := by
  rw [← zpow_natCast,← zpow_mul,← zpow_natCast,← zpow_mul,mul_comm]

include ha hw in
lemma cyclic {x : G} (hx : x ∈ I) : ∃ k : ℤ, A τ ^ k = A x := by
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let H := (Subgroup.zpowers (A τ)).comap A
  have sub : Subgroup.closure (insert τ (D.W : Set G)) ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl|hx)
    · exact Subgroup.mem_zpowers _
    · exact Subgroup.mem_zpowers_iff.mpr ⟨0,by rw [zpow_zero,MonoidHom.mem_ker.mp (hw hx)]⟩
  have h := Subgroup.topologicalClosure_minimal _ sub
    ((isClosed_discrete (Subgroup.zpowers (A τ) : Set E)).preimage ha.continuous)
  rw [D.tame] at h
  exact Subgroup.mem_zpowers_iff.mp (h hx)

include ha hw in
lemma cyclic_stage (p n : ℕ) {x : G} (hx : x ∈ stage D p n) :
    ∃ k : ℤ, (A τ ^ (p^n)) ^ k = A x := by
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let H := (Subgroup.zpowers (A τ ^ (p^n))).comap A
  have sub : Subgroup.closure (generators D p n) ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro y (hy|⟨t,ht,rfl⟩)
    · exact Subgroup.mem_zpowers_iff.mpr ⟨0,by rw [zpow_zero,MonoidHom.mem_ker.mp (hw hy)]⟩
    · obtain ⟨k,hk⟩ := cyclic D A ha hw ht
      apply Subgroup.mem_zpowers_iff.mpr
      exact ⟨k,by rw [map_pow,← hk,swap]⟩
  have h := Subgroup.topologicalClosure_minimal _ sub
    ((isClosed_discrete (Subgroup.zpowers (A τ ^ (p^n)) : Set E)).preimage ha.continuous)
  exact Subgroup.mem_zpowers_iff.mp (h hx)

include ha hw in
lemma annihilates {n : ℕ} (ht : A τ ^ (p^n) = 1) : kernel D p ≤ A.ker := by
  intro x hx
  obtain ⟨k,hk⟩ := cyclic_stage D A ha hw p n (Subgroup.mem_iInf.mp hx n)
  rw [MonoidHom.mem_ker,← hk,ht,one_zpow]

include ha hw in
lemma coprime_exponent {n m : ℕ} (h : Nat.card E = p^n * m) {x : G}
    (hx : x ∈ kernel D p) : A x ^ m = 1 := by
  obtain ⟨k,hk⟩ := cyclic_stage D A ha hw p n (Subgroup.mem_iInf.mp hx n)
  rw [← hk,swap,← pow_mul,← h,pow_card_eq_one',one_zpow]

#print axioms annihilates
#print axioms coprime_exponent
end NewProof.Selmer.Primary
