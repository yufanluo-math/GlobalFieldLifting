module

public import Unconditional.EulerGap

@[expose] public section


/-!
# Reduced representatives of prime torsion classes

Fix a degree-one prime P. For a degree-zero class c choose the least
m such that c + mP contains an effective divisor A. Then L(A) consists
of constants. If pc = 0, choose x with div(x) = p(A − mP). The divisor
NP − A, for N = 4g + 1, has enough sections to generate at every prime
in the support of A. All bounds can use any integer upper bound on g.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]

theorem pos_rank_of_deg {D : Divisor k K} (h : genusInt k K ≤ deg D) : 0 < finrank k (L D) := by
  have := le_genusInt D
  omega

theorem reduced_rep {P : Place k K} (hp : P.deg = 1) {g : ℕ}
    (hg : genusInt k K ≤ g) (c : Pic0 k K) :
    ∃ (m : ℕ) (A : Divisor k K), m ≤ g ∧ 0 ≤ A ∧ deg A = m ∧ finrank k (L A) = 1 ∧
      QuotientAddGroup.mk' (principalDivisors k K) (A - m • pointDivisor P) = c.val := by
  classical
  let E := pointDivisor P
  let q := QuotientAddGroup.mk' (principalDivisors k K)
  obtain ⟨D,hD⟩ := QuotientAddGroup.mk'_surjective (principalDivisors k K) c.val
  have hd : deg D = 0 := by
    change Pic.deg ((QuotientAddGroup.mk' (principalDivisors k K)) D) = 0
    rw [hD]
    exact c.property
  have he (i : ℕ) : deg (D + i • E) = i := by
    unfold E
    rw [map_add,hd,zero_add,map_nsmul,deg_pointDivisor,hp,nsmul_eq_mul]; simp
  let f (i : ℕ) := finrank k (L (D + i • E))
  have hfg : 0 < f g := pos_rank_of_deg ((he g).symm ▸ hg)
  have hes : ∃ i : ℕ, 0 < f i := ⟨g,hfg⟩
  let m := Nat.find hes
  have hm : 0 < f m := Nat.find_spec hes
  have hn : m ≤ g := Nat.find_min' hes hfg
  have h0 : finrank k (L (D + m • E - pointDivisor P)) = 0 := by
    by_cases hm0 : m = 0
    · apply zero_of_neg_deg
      rw [map_sub,he,hm0,deg_pointDivisor,hp]; decide
    obtain ⟨n,hs⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hh : ¬0 < f n := Nat.find_min hes (show n < m by omega)
    rw [hs,succ_nsmul,← add_assoc]
    change finrank k (L (D + n • E + E - E)) = 0
    rw [add_sub_cancel_right]
    exact Nat.eq_zero_of_not_pos hh
  have h1 := increment_le_one hp (D + m • E)
  rw [h0] at h1
  have hr : finrank k (L (D + m • E)) = 1 := by unfold f at hm; omega
  obtain ⟨z,hz⟩ := finrank_pos_iff_exists_ne_zero.mp hm
  have hz0 : z.val ≠ 0 := fun h => hz (Subtype.ext h)
  have hzq : q (divisor z.val) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (mem_principalDivisors.mpr ⟨z.val,hz0,rfl⟩)
  refine ⟨m,D + m • E + divisor z.val,hn,?_,?_,?_,?_⟩
  · rw [add_comm]; exact (mem_L_iff_le hz0).mp z.property
  · rw [map_add,deg_divisor,he,add_zero]
  · rw [finrank_L_add_divisor _ hz0,hr]
  · change q (D + m • E + divisor z.val - m • E) = _
    rw [map_sub,map_add,hzq,add_zero,map_add,add_sub_cancel_right]
    exact hD

theorem principal_torsion {c : Pic0 k K} {p : ℕ} (hc : p • c = 0)
    {D : Divisor k K} (hD : QuotientAddGroup.mk' (principalDivisors k K) D = c.val) :
    ∃ x : K, x ≠ 0 ∧ divisor x = p • D := by
  apply mem_principalDivisors.mp
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' (principalDivisors k K) (p • D) = 0
  rw [map_nsmul,hD]
  exact congrArg Subtype.val hc

theorem constant_of_rank_one {A : Divisor k K} (ha : 0 ≤ A)
    (hr : finrank k (L A) = 1) {x : K} (hx : x ∈ L A) :
    ∃ c : k, x = algebraMap k K c := by
  have hone : (1 : K) ∈ L A := by
    rw [mem_L_iff_le one_ne_zero,divisor_one,zero_add]; exact ha
  let u : L A := ⟨1,hone⟩
  have hu : u ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h : (1 : K) = 0)
  obtain ⟨a,ha'⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hr (⟨x,hx⟩ : L A)
  have h := congrArg Subtype.val ha'
  change ((a • u : L A) : K) = x at h
  rw [Submodule.coe_smul,Algebra.smul_def] at h
  exact ⟨a,by simpa [u] using h.symm⟩

omit [IsFunctionField k K] in
theorem deg_le_of_mem {A : Divisor k K} (ha : 0 ≤ A) {v : Place k K} (hv : A v ≠ 0) :
    (v.deg : ℤ) ≤ deg A := by
  have he : pointDivisor v ≤ A := by
    classical
    rw [Finsupp.le_def]
    intro w
    have hn : 0 ≤ A w := Finsupp.le_def.mp ha w
    rw [pointDivisor,Finsupp.single_apply]
    split_ifs with h
    · subst w; omega
    · exact hn
  have hh := deg_nonneg (sub_nonneg.mpr he)
  rw [map_sub,deg_pointDivisor] at hh
  omega

theorem generating_rank {P : Place k K} (hp : P.deg = 1) {g : ℕ}
    (hg : genusInt k K ≤ g) {A : Divisor k K} (ha : 0 ≤ A) (hd : deg A ≤ g)
    {v : Place k K} (hv : A v ≠ 0) :
    let D := (4*g+1) • pointDivisor P - A
    L D ≠ L (D - pointDivisor v) := by
  intro D
  have hdeg : deg D = 4 * (g : ℤ) + 1 - deg A := by
    unfold D
    rw [map_sub,map_nsmul,deg_pointDivisor,hp,nsmul_eq_mul]; push_cast; ring
  have hsub : deg (D-pointDivisor v) = deg D - v.deg := by rw [map_sub,deg_pointDivisor]
  have hl := deg_le_of_mem ha hv
  have h₁ := nonspecial hp (D:=D) (by omega) (by omega)
  have h₂ := nonspecial hp (D:=D-pointDivisor v) (by omega) (by omega)
  have hpv := v.deg_pos
  intro h
  rw [h] at h₁
  omega

#print axioms reduced_rep
#print axioms generating_rank
end GlobalProof.FF.EulerGrowth
end
