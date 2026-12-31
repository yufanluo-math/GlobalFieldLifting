module

public import Unconditional.CGExistsBoundDegSubFinrankL

@[expose] public section


/-!
# Finiteness of degree-zero divisor classes over finite constants

For a fixed degree bound choose a divisor A of sufficiently large
degree. Every effective divisor D of that bounded degree satisfies
D ≤ div(x) + A for some nonzero x in L(A). There are only finitely
many such x, and each interval of effective divisors is finite.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem bounded_divisors (A : Divisor k K) : (Set.Icc (0 : Divisor k K) A).Finite := by
  classical
  let t (D : Set.Icc (0 : Divisor k K) A) (i : A.support) : Set.Icc (0 : ℤ) (A i) :=
    ⟨D.val i, Finsupp.le_def.mp D.property.1 i, Finsupp.le_def.mp D.property.2 i⟩
  have out (D : Set.Icc (0 : Divisor k K) A) (i : Place k K) (hi : i ∉ A.support) :
      D.val i = 0 := by
    have a : A i = 0 := Finsupp.notMem_support_iff.mp hi
    exact le_antisymm ((Finsupp.le_def.mp D.property.2 i).trans a.le)
      (Finsupp.le_def.mp D.property.1 i)
  rw [Set.finite_coe_iff.symm]
  apply Finite.of_injective t
  intro D E e
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ A.support
  · exact congrArg Subtype.val (congrFun e ⟨i,hi⟩)
  · exact (out D i hi).trans (out E i hi).symm

variable [IsFunctionField k K]

theorem large_degree (n : ℤ) : ∃ A : Divisor k K, n ≤ deg A := by
  obtain ⟨v⟩ := Place.nonempty (k:=k) (K:=K)
  refine ⟨Finsupp.single v n.toNat,?_⟩
  rw [deg_single]
  have h : (1 : ℤ) ≤ v.deg := by exact_mod_cast v.deg_pos
  have hx := mul_le_mul_of_nonneg_left h (Int.natCast_nonneg n.toNat)
  rw [mul_one] at hx
  exact (Int.self_le_toNat n).trans hx

theorem nonzero_space {A : Divisor k K} (h : genusInt k K ≤ deg A) :
    ∃ x : K, x ≠ 0 ∧ 0 ≤ divisor x + A := by
  have he := le_genusInt A
  have hl : 0 < finrank k (L A) := by omega
  obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp hl
  have hn : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  exact ⟨x.val,hn,(mem_L_iff_le hn).mp x.property⟩

variable [Finite k]

theorem effective_finite (n : ℤ) :
    {D : Divisor k K | 0 ≤ D ∧ deg D ≤ n}.Finite := by
  obtain ⟨A,hA⟩ := large_degree (k:=k) (K:=K) (genusInt k K + n)
  letI : Finite (L A) := Module.finite_of_finite k
  apply (Set.finite_iUnion fun x : L A => bounded_divisors (divisor x.val + A)).subset
  rintro D ⟨hD,hd⟩
  have he : genusInt k K ≤ deg (A-D) := by rw [map_sub]; omega
  obtain ⟨x,hx,h⟩ := nonzero_space he
  rw [← add_sub_assoc,sub_nonneg] at h
  have hm := (mem_L_iff_le (D:=A) hx).mpr (hD.trans h)
  exact Set.mem_iUnion.mpr ⟨⟨x,hm⟩,hD,h⟩

theorem finite_places (n : ℕ) : {v : Place k K | v.deg ≤ n}.Finite := by
  let f (v : Place k K) : Divisor k K := Finsupp.single v 1
  have hinj : Function.Injective f := by
    intro v w h
    by_contra hn
    have he := DFunLike.congr_fun h v
    simp [f,hn] at he
  apply (effective_finite (k:=k) (K:=K) n).preimage hinj.injOn |>.subset
  intro v hv
  change 0 ≤ Finsupp.single v (1 : ℤ) ∧ deg (Finsupp.single v 1) ≤ n
  rw [deg_single,one_mul]
  exact ⟨Finsupp.single_nonneg.mpr (by decide),by exact_mod_cast (show v.deg ≤ n from hv)⟩

variable (k K) in
theorem pic_finite : Finite (Pic0 k K) := by
  obtain ⟨A,hA⟩ := large_degree (k:=k) (K:=K) (genusInt k K)
  let q := QuotientAddGroup.mk' (principalDivisors k K)
  let t (D : Divisor k K) := q D - q A
  have hs : (Pic0 k K : Set (Pic k K)) ⊆
      t '' {D : Divisor k K | 0 ≤ D ∧ deg D ≤ deg A} := by
    intro c hc
    obtain ⟨D,rfl⟩ := QuotientAddGroup.mk'_surjective (principalDivisors k K) c
    have hd : deg D = 0 := hc
    have h : genusInt k K ≤ deg (D+A) := by rw [map_add,hd,zero_add]; exact hA
    obtain ⟨x,hx,hp⟩ := nonzero_space h
    have hq : q (divisor x) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (mem_principalDivisors.mpr ⟨x,hx,rfl⟩)
    refine ⟨divisor x + (D+A),⟨hp,?_⟩,?_⟩
    · rw [map_add,deg_divisor,map_add,hd,zero_add,zero_add]
    · unfold t
      rw [map_add,hq,zero_add,map_add,add_sub_cancel_right]
  exact ((effective_finite (k:=k) (K:=K) (deg A)).image t |>.subset hs).to_subtype

#print axioms effective_finite
#print axioms pic_finite
end GlobalProof.FF.EulerGrowth
end
