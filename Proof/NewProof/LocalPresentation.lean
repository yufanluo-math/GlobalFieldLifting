module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalUnramified
public import NewProof.LocalCycle
public import NewProof.TameInertia
public import NewProof.BrauerLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The ordinary local tame presentation at residue cardinality q
in finite quotients. We derive generation for arbitrary continuous
functions multiplicative on inertia, and show that replacing the
Frobenius by φ τ^z preserves the presentation. -/
noncomputable section
namespace NewProof.Local
open Mixed

variable {G H E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [Group E] {I : Subgroup G} {φ τ : G} {q p : ℕ}

structure Presentation (I : Subgroup G) (φ τ : G) (q : ℕ) where
  W : Subgroup G
  wild : W ≤ I
  primary : ∀ {U : Type} [Group U] (A : W →* U), IsLocallyConstant A →
    ∀ x, ∃ n : ℕ, A x ^ (q^n) = 1
  tame : (Subgroup.closure (insert τ (W : Set G))).topologicalClosure = I
  relation : φ*τ*φ⁻¹/(τ^q) ∈ W
  realize : ∀ {U : Type} [Group U] [Finite U] (F T : U), F*T*F⁻¹ = T^q →
    ∃ A : G →* U, IsLocallyConstant A ∧ W ≤ A.ker ∧ A φ = F ∧ A τ = T

namespace Presentation
variable (P : Presentation I φ τ q)

theorem wild_order (A : G →* E) (ha : IsLocallyConstant A) (g : G) (hg : g ∈ P.W) :
    ∃ r : ℕ, A g ^ (q^r) = 1 :=
  P.primary (A.comp P.W.subtype) (ha.comp_continuous continuous_subtype_val) ⟨g,hg⟩

theorem on_inertia (f : G → E) (hf : IsLocallyConstant f)
    (hm : ∀ a ∈ I, ∀ b ∈ I, f (a*b) = f a * f b)
    (hw : ∀ a ∈ P.W, f a = 1) (ht : f τ = 1) :
    ∀ a ∈ I, f a = 1 := by
  let K : Subgroup G := {
    carrier := {x | x ∈ I ∧ f x = 1}
    one_mem' := ⟨I.one_mem,hw 1 P.W.one_mem⟩
    mul_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨I.mul_mem hx hy, by rw [hm x hx y hy,hx',hy',one_mul]⟩
    inv_mem' := by
      rintro x ⟨hx,hx'⟩
      refine ⟨I.inv_mem hx,?_⟩
      have h := hm x hx _ (I.inv_mem hx)
      rwa [mul_inv_cancel,hx',one_mul,hw 1 P.W.one_mem,eq_comm] at h }
  have hle : Subgroup.closure (insert τ (P.W : Set G)) ≤ K := by
    rw [Subgroup.closure_le]
    rintro a (rfl|ha)
    · exact ⟨P.tame ▸ (Subgroup.closure _).le_topologicalClosure
        (Subgroup.subset_closure (Set.mem_insert a (P.W : Set G))),ht⟩
    · exact ⟨P.wild ha,hw a ha⟩
  have hc : IsClosed (I : Set G) := by
    rw [← P.tame]
    exact Subgroup.isClosed_topologicalClosure _
  have h := Subgroup.topologicalClosure_minimal _ hle (hc.inter (hf.isClosed_fiber 1))
  rw [P.tame] at h
  exact fun _ ha => (h ha).2

include P in
theorem p_generator (hp : p.Coprime q) (f : G → E) (hf : IsLocallyConstant f)
    (hm : ∀ a ∈ I, ∀ b ∈ I, f (a*b) = f a * f b)
    (k : ℕ) (hk : ∀ a ∈ I, f a ^ (p^k) = 1) (ht : f τ = 1) :
    ∀ a ∈ I, f a = 1 := by
  have h1 : f 1 = 1 := by
    have h := hm 1 I.one_mem 1 I.one_mem
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  let A : P.W →* E := {
    toFun := f ∘ P.W.subtype
    map_one' := h1
    map_mul' x y := hm _ (P.wild x.property) _ (P.wild y.property) }
  apply P.on_inertia f hf hm _ ht
  intro a ha
  obtain ⟨r,hr⟩ := P.primary A (hf.comp_continuous continuous_subtype_val) ⟨a,ha⟩
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hk a (P.wild ha)))
    (orderOf_dvd_of_pow_eq_one hr)
  rw [(hp.pow k r).gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

theorem unique (U : Unramified I φ) (A B : G →* E)
    (ha : IsLocallyConstant A) (hb : IsLocallyConstant B)
    (hu : P.W ≤ A.ker) (hv : P.W ≤ B.ker) (he : A φ = B φ) (he' : A τ = B τ) : A = B := by
  have hc : IsClosed (A.eqLocus B : Set G) := isClosed_eq_of_lc ha hb
  have hI : I ≤ A.eqLocus B := by
    rw [← P.tame]
    apply Subgroup.topologicalClosure_minimal _ _ hc
    rw [Subgroup.closure_le]
    rintro g (rfl|hg)
    · exact he'
    · exact (show A g = 1 from hu hg).trans (show B g = 1 from hv hg).symm
  have hle : Subgroup.closure (insert φ (I : Set G)) ≤ A.eqLocus B := by
    rw [Subgroup.closure_le]
    rintro g (rfl|hg)
    · exact he
    · exact hI hg
  have h := Subgroup.topologicalClosure_minimal _ hle hc
  rw [U.dense] at h
  exact MonoidHom.ext fun g => h (Subgroup.mem_top g)

def shifted (U : Unramified I φ) (z : ℤ) : Mixed.Tame G (φ*τ^z) τ q where
  W := P.W
  wild := P.wild_order
  realize := by
    intro E _ _ F T h
    have hc : (F*(T^z)⁻¹)*T*(F*(T^z)⁻¹)⁻¹ = T^q := by
      rw [mul_inv_rev, inv_inv, mul_assoc F,
        (Commute.refl T).zpow_left z |>.inv_left |>.eq]
      simp only [mul_assoc, inv_mul_cancel_left]
      exact (mul_assoc _ _ _).symm.trans h
    obtain ⟨A,ha,hw,hf,ht⟩ := P.realize _ _ hc
    exact ⟨A,ha,hw,by rw [map_mul,map_zpow,hf,ht,inv_mul_cancel_right],ht⟩
  unique := by
    intro E _ _ A B ha hb hu hv he he'
    rw [map_mul,map_mul,map_zpow,map_zpow,he'] at he
    exact P.unique U A B ha hb hu hv (mul_right_cancel he) he'

end Presentation
end NewProof.Local
