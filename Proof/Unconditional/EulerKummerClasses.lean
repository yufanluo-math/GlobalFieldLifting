module

public import Unconditional.EulerKummerConstants

@[expose] public section


/-!
# Bounding Kummer classes unramified outside a finite set

Partition the representatives according to their orders modulo p at
the exceptional primes. Within one part, divide by a fixed member;
the divisors become divisible by p. Their quotients by p give classes
in Pic⁰[p]. The remaining ratios are constant up to p-th powers.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 170000
set_option Elab.async false

variable {k K I : Type} [Field k] [Field K] [Algebra k K]
  {p g : ℕ}

theorem divide_divisor (D : Divisor k K) (h : ∀ v, (p : ℤ) ∣ D v) :
    ∃ B : Divisor k K, p • B = D := by
  refine ⟨D.mapRange (fun z => z / (p : ℤ)) (by simp),?_⟩
  ext v
  rw [Finsupp.smul_apply,Finsupp.mapRange_apply,nsmul_eq_mul]
  exact Int.mul_ediv_cancel' (h v)

variable [IsFunctionField k K] [Finite k] [NeZero p]

theorem principal_classes (x : I → Kˣ) (hs : separated p x)
    (hc : ∀ i j, ∃ u : Kˣ, (divisor (x i / x j : Kˣ).val : Divisor k K) =
      p • divisor u.val) :
    Finite I ∧ Nat.card I ≤ p := by
  rcases isEmpty_or_nonempty I with h | hw
  · exact bounded_empty _
  let w := Classical.choice hw
  choose u hu using fun i => hc i w
  let a (i : I) := (x i / x w) / u i ^ p
  have ha (i) : (divisor (a i).val : Divisor k K) = 0 := by
    unfold a
    rw [div_ratio,unit_divisor_pow,hu,sub_self]
  apply constant_classes a _ ha
  intro i j t e
  apply hs i j (t * (u i / u j))
  rw [mul_pow,div_pow,e]
  unfold a
  rw [div_div_div_comm,div_mul_cancel,div_div_div_cancel_right]

theorem divisible_classes (P : Place k K) (hP : P.deg = 1) (hg : genusInt k K ≤ g)
    (hp : (p : K) ≠ 0) (x : I → Kˣ) (hs : separated p x)
    (hc : ∀ i j (v : Place k K), (p : ℤ) ∣ v.ord (x i / x j : Kˣ).val) :
    Finite I ∧ Nat.card I ≤ picBound p g * p := by
  rcases isEmpty_or_nonempty I with h | hw
  · exact bounded_empty _
  let w := Classical.choice hw
  choose d hd using fun i => divide_divisor (divisor (x i / x w : Kˣ).val) (hc i w)
  let q := QuotientAddGroup.mk' (principalDivisors k K)
  have hz (i) : deg (d i) = 0 := by
    have h := congrArg deg (hd i)
    rw [map_nsmul,deg_divisor] at h
    exact (nsmul_right_injective (NeZero.ne p)) (h.trans (smul_zero _).symm)
  have ht (i) : p • q (d i) = 0 := by
    rw [← map_nsmul,hd]
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (mem_principalDivisors.mpr ⟨_,(x i / x w).ne_zero,rfl⟩)
  let f (i : I) : {c : Pic0 k K // p • c = 0} :=
    ⟨⟨q (d i),hz i⟩,Subtype.ext (ht i)⟩
  haveI := pic_finite k K
  refine bounded_mono (bounded_fibres f (n:=p) ?_)
    (Nat.mul_le_mul_right p (pic_torsion_bound (NeZero.pos p) hp hP hg))
  intro c
  let R := {i : I // f i = c}
  refine principal_classes (k:=k) (I:=R) (fun i => x i.val)
    (fun i j u h => Subtype.ext (hs _ _ u h)) ?_
  intro i j
  have he : q (d i.val - d j.val) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact congrArg (fun z : {a : Pic0 k K // p • a = 0} => z.val.val)
      (i.property.trans j.property.symm)
  obtain ⟨u,hu,hd'⟩ := mem_principalDivisors.mp ((QuotientAddGroup.eq_zero_iff _).mp he)
  refine ⟨Units.mk0 u hu,?_⟩
  change divisor (x i.val / x j.val : Kˣ).val = p • (divisor u : Divisor k K)
  rw [hd',smul_sub,hd,hd,div_ratio,div_ratio,div_ratio,sub_sub_sub_cancel_right]

def classBound (p g s : ℕ) := p^s * (picBound p g * p)

theorem kummer_classes (P : Place k K) (hP : P.deg = 1) (hg : genusInt k K ≤ g)
    (hp : (p : K) ≠ 0) (S : Finset (Place k K)) (x : I → Kˣ) (hs : separated p x)
    (hc : ∀ i (v : Place k K), v ∉ S → (p : ℤ) ∣ v.ord (x i).val) :
    Finite I ∧ Nat.card I ≤ classBound p g S.card := by
  let f (i : I) (v : S) := (v.val.ord (x i).val : ZMod p)
  have hcard : Nat.card (S → ZMod p) = p^S.card := by
    rw [Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card,Fintype.card_coe]
  unfold classBound
  rw [← hcard]
  apply bounded_fibres f
  intro b
  let R := {i : I // f i = b}
  refine divisible_classes P hP hg hp (I:=R) (fun i => x i.val)
    (fun i j u h => Subtype.ext (hs _ _ u h)) ?_
  intro i j v
  rw [Units.val_div_eq_div_val,Place.ord_div _ (x i.val).ne_zero (x j.val).ne_zero]
  by_cases hv : v ∈ S
  · apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp
    exact congrFun (j.property.trans i.property.symm) ⟨v,hv⟩
  exact dvd_sub (hc _ _ hv) (hc _ _ hv)

#print axioms kummer_classes
end GlobalProof.FF.EulerGrowth
end
