module

public import Unconditional.EulerPic

@[expose] public section


/-!
# Equidistribution in high degrees

The elementary Riemann inequality implies equality for all sufficiently
large degrees. The nonzero elements of the Riemann space over each
divisor are a disjoint union of copies of the same group of constant
units, indexed by effective representatives of the divisor class.
-/
noncomputable section
namespace GlobalProof.FF.Kummer.Norm
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Module
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 13000
set_option synthInstance.maxHeartbeats 125000
set_option Elab.async false

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]

abbrev cls : Divisor k K →+ Pic k K := QuotientAddGroup.mk' (principalDivisors k K)

theorem high_rank :
    ∃ N : ℕ, ∀ D : Divisor k K, (N : ℤ) ≤ deg D →
      deg D + 1 - (finrank k (L D) : ℤ) = genusInt k K := by
  obtain ⟨A,hA⟩ := exists_eq_genusInt (k := k) (K := K)
  refine ⟨(deg A + genusInt k K).toNat,?_⟩
  intro D hd
  have hl : genusInt k K ≤ deg (D-A) := by rw [map_sub]; omega
  have pos : 0 < finrank k (L (D-A)) := by
    have h := le_genusInt (D-A)
    omega
  obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp pos
  have nz : x.val ≠ 0 := fun e => hx (Subtype.ext e)
  have le := (mem_L_iff_le nz).mp x.property
  rw [← add_sub_assoc,sub_nonneg,add_comm] at le
  have h := eq_genusInt_of_le hA le
  rw [finrank_L_add_divisor _ nz,map_add,deg_divisor,add_zero] at h
  exact h

abbrev effectiveClass (x : Pic k K) := {D : Divisor k K // 0 ≤ D ∧ cls D = x}
abbrev constants (k K : Type) [Field k] [Field K] [Algebra k K] [IsFunctionField k K] :=
  {x : Kˣ // divisor x.val = (0 : Divisor k K)}

def nonzeroSections (D : Divisor k K) :=
  {x : Kˣ // 0 ≤ divisor x.val + D}

def sectionEquiv (D : Divisor k K) : nonzeroSections D ≃ {x : L D // x ≠ 0} where
  toFun x := ⟨⟨x.val.val,(mem_L_iff_le x.val.ne_zero).mpr x.property⟩,
    fun e => x.val.ne_zero (congrArg Subtype.val e)⟩
  invFun x := by
    have h : x.val.val ≠ 0 := fun e => x.property (Subtype.ext e)
    exact ⟨Units.mk0 _ h,(mem_L_iff_le h).mp x.val.property⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

theorem principal_lift (D : Divisor k K) (E : effectiveClass (cls D)) :
    ∃ x : Kˣ, divisor x.val + D = E.val := by
  have h : (QuotientAddGroup.mk D : Pic k K) = QuotientAddGroup.mk E.val := E.property.2.symm
  rw [QuotientAddGroup.eq] at h
  obtain ⟨x,hx,e⟩ := mem_principalDivisors.mp h
  exact ⟨Units.mk0 x hx,by change divisor x + D = E.val; rw [e]; abel⟩

theorem class_count (D : Divisor k K) :
    Nat.card (effectiveClass (cls D)) * Nat.card (constants k K) =
      Nat.card {x : L D // x ≠ 0} := by
  choose s hs using principal_lift D
  let F (a : effectiveClass (cls D) × constants k K) : Kˣ := s a.1 * a.2.val
  have eF (a) : divisor (F a).val + D = a.1.val := by
    unfold F
    rw [Units.val_mul,divisor_mul (s a.1).ne_zero a.2.val.ne_zero,a.2.property,add_zero,hs]
  let f (a : effectiveClass (cls D) × constants k K) : nonzeroSections D :=
    ⟨F a,by rw [eF]; exact a.1.property.1⟩
  have inj : Function.Injective f := by
    intro a b e
    have eq : F a = F b := congrArg Subtype.val e
    have h : a.1 = b.1 := Subtype.ext (by rw [← eF a,← eF b,eq])
    apply Prod.ext h
    unfold F at eq
    rw [h] at eq
    exact Subtype.ext (mul_left_cancel eq)
  have onto : Function.Surjective f := by
    intro x
    have hz : cls (divisor x.val.val : Divisor k K) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (mem_principalDivisors.mpr ⟨_,x.val.ne_zero,rfl⟩)
    let E : effectiveClass (cls D) :=
      ⟨divisor x.val.val + D,x.property,by rw [map_add,hz,zero_add]⟩
    have eq : (divisor (s E).val : Divisor k K) = divisor x.val.val :=
      add_right_cancel (hs E)
    have he : (divisor (x.val / s E).val : Divisor k K) = 0 := by
      rw [Units.val_div_eq_div_val,divisor_div x.val.ne_zero (s E).ne_zero,eq,sub_self]
    exact ⟨(E,⟨x.val / s E,he⟩),Subtype.ext (mul_div_cancel _ _)⟩
  rw [← Nat.card_prod,Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩),
    Nat.card_congr (sectionEquiv D)]

variable [Finite k]

theorem constants_pos : 0 < Nat.card (constants k K) := by
  letI : Nonempty (constants k K) := ⟨⟨1,divisor_one⟩⟩
  letI : Finite (L (0 : Divisor k K)) := Module.finite_of_finite k
  let f : constants k K → L (0 : Divisor k K) := fun x =>
    ⟨x.val.val,(mem_L_iff_le x.val.ne_zero).mpr (by rw [x.property,add_zero])⟩
  letI : Finite (constants k K) :=
    Finite.of_injective f (fun _ _ e => Subtype.ext (Units.ext (congrArg Subtype.val e)))
  exact Nat.card_pos

theorem uniform_classes :
    ∃ N : ℕ, ∀ x y : Pic k K, (N : ℤ) ≤ Pic.deg x → Pic.deg x = Pic.deg y →
      Nat.card (effectiveClass x) = Nat.card (effectiveClass y) := by
  obtain ⟨N,h⟩ := high_rank (k := k) (K := K)
  refine ⟨N,?_⟩
  intro x y hx e
  obtain ⟨D,rfl⟩ := (QuotientAddGroup.mk'_surjective (principalDivisors k K)) x
  obtain ⟨E,rfl⟩ := (QuotientAddGroup.mk'_surjective (principalDivisors k K)) y
  change (N : ℤ) ≤ deg D at hx
  change deg D = deg E at e
  have er : finrank k (L D) = finrank k (L E) := by
    have h1 := h D hx
    have h2 := h E (hx.trans_eq e)
    omega
  let l := LinearEquiv.ofFinrankEq (L D) (L E) er
  apply Nat.eq_of_mul_eq_mul_right (constants_pos (k := k) (K := K))
  rw [class_count,class_count]
  exact Nat.card_congr (Equiv.subtypeEquiv l.toEquiv (fun x => (map_ne_zero_iff l l.injective).symm))

#print axioms uniform_classes
end GlobalProof.FF.Kummer.Norm
end
