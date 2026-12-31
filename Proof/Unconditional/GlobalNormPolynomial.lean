module

public import Unconditional.GlobalNormSieve

@[expose] public section


/-!
# Polynomiality for characters nontrivial on degree zero

In the sum over high effective divisors, group the terms first by
the class c and then by the class c-a, for one fixed degree-zero
class a. Equal numbers of effective representatives give a factor
χ(a) between the two sums.
-/
noncomputable section
namespace GlobalProof.FF.Kummer.Norm
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor Finset Polynomial
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500
set_option synthInstance.maxHeartbeats 125000
set_option Elab.async false

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K] [Finite k]
    {B : Type} [Field B]
    (χ : Pic k K →+ Additive Bˣ) (N J : ℕ)

def highPart : Finset (Divisor k K) := (effective N).filter (fun D => (J : ℤ) ≤ deg D)

def weight (c : Pic k K) : B[X] := C (χ c).toMul.val * X^(Pic.deg c).toNat

omit [Finite k] in
theorem weight_add (c a : Pic k K) (ha : Pic.deg a = 0) :
    weight χ (c+a) = C (χ a).toMul.val * weight χ c := by
  simp only [weight,map_add,ha,add_zero,toMul_add,Units.val_mul,map_mul]
  rw [mul_assoc,mul_left_comm]

theorem high_fiber_count (c : Pic k K) (hc : (J : ℤ) ≤ Pic.deg c) (hc' : Pic.deg c ≤ N) :
    ((highPart N J).filter (fun D => cls D = c)).card = Nat.card (effectiveClass c) := by
  let I := (highPart N J).filter (fun D : Divisor k K => cls D = c)
  have eq (D : Divisor k K) : D ∈ I ↔ 0 ≤ D ∧ cls D = c := by
    rw [show I = _ from rfl,Finset.mem_filter,highPart,Finset.mem_filter,mem_effective]
    constructor
    · exact fun h => ⟨h.1.1.1,h.2⟩
    · rintro ⟨h,rfl⟩
      exact ⟨⟨⟨h,hc'⟩,hc⟩,rfl⟩
  let e : ↥I ≃ effectiveClass c := Equiv.subtypeEquiv (Equiv.refl _) eq
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem high_fiber_sum (c : Pic k K) (hc : (J : ℤ) ≤ Pic.deg c) (hc' : Pic.deg c ≤ N) :
    ∑ D ∈ highPart N J with cls D = c, weight χ (cls D) =
      Nat.card (effectiveClass c) • weight χ c := by
  rw [← high_fiber_count N J c hc hc',← Finset.sum_const]
  exact Finset.sum_congr rfl fun _ h => congrArg (weight χ) (Finset.mem_filter.mp h).2

theorem high_sum_zero (uniform : ∀ x y : Pic k K, (J : ℤ) ≤ Pic.deg x →
      Pic.deg x = Pic.deg y → Nat.card (effectiveClass x) = Nat.card (effectiveClass y))
    (a : Pic k K) (ha : Pic.deg a = 0) (ne : χ a ≠ 0) :
    ∑ D ∈ highPart N J, weight χ (cls D) = 0 := by
  let S : Finset (Divisor k K) := highPart N J
  let T := S.image cls ∪ S.image (fun D => cls D - a)
  let u := C (χ a).toMul.val
  have nu : u ≠ 1 := by
    intro he
    exact ne (Additive.toMul.injective
      (Units.ext (C_injective (he.trans (map_one C).symm))))
  have bound (D : Divisor k K) (hd : D ∈ S) : (J : ℤ) ≤ Pic.deg (cls D) ∧ Pic.deg (cls D) ≤ N := by
    change D ∈ highPart N J at hd
    rw [highPart,mem_filter,mem_effective] at hd
    exact ⟨hd.2,hd.1.2⟩
  have ys (c : Pic k K) (hc : c ∈ T) : (J : ℤ) ≤ Pic.deg c ∧ Pic.deg c ≤ N := by
    rcases Finset.mem_union.mp hc with h|h
    · obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp h
      exact bound D hd
    · obtain ⟨D,hd,rfl⟩ := Finset.mem_image.mp h
      rw [map_sub,ha,sub_zero]
      exact bound D hd
  let w (D : Divisor k K) := weight χ (cls D)
  have id₁ := Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := cls)
    (fun D h => Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ h))) w
  have id₂ := Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := fun D => cls D - a)
    (fun D h => Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ h))) w
  have eq : (∑ D ∈ S, w D) = u * ∑ D ∈ S, w D := by
    conv_lhs => rw [← id₂]
    conv_rhs => rw [← id₁,mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    have h := ys c hc
    have e : Pic.deg (c+a) = Pic.deg c := by rw [map_add,ha,add_zero]
    have hf : S.filter (fun D => cls D - a = c) = S.filter (fun D => cls D = c+a) :=
      Finset.filter_congr (fun _ _ => sub_eq_iff_eq_add)
    rw [hf,show S = highPart N J from rfl]
    unfold w
    rw [high_fiber_sum χ N J (c+a) (h.1.trans_eq e.symm) (e.trans_le h.2),
      high_fiber_sum χ N J c h.1 h.2,uniform c (c+a) h.1 e.symm,weight_add χ c a ha,nsmul_eq_mul,nsmul_eq_mul,mul_left_comm]
  by_contra hn
  exact nu (mul_right_cancel₀ hn (eq.symm.trans (one_mul _).symm))

def series : B[X] := ∑ D ∈ effective N, weight χ (cls D)

theorem series_degree (uniform : ∀ x y : Pic k K, (J : ℤ) ≤ Pic.deg x →
      Pic.deg x = Pic.deg y → Nat.card (effectiveClass x) = Nat.card (effectiveClass y))
    (a : Pic k K) (ha : Pic.deg a = 0) (ne : χ a ≠ 0) :
    (series χ N).natDegree ≤ J := by
  unfold series
  rw [← Finset.sum_filter_add_sum_filter_not (effective N) (fun D => (J : ℤ) ≤ deg D),
    show (∑ D ∈ effective N with (J : ℤ) ≤ deg D, weight χ (cls D)) = 0 from
      high_sum_zero χ N J uniform a ha ne,zero_add]
  apply natDegree_sum_le_of_forall_le
  intro D hD
  have h := (Finset.mem_filter.mp hD).2
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  change (deg D).toNat ≤ J
  omega

theorem series_eval {R : Type} [CommRing R] (f : B →+* R) (x : R) :
    eval₂RingHom f x (series χ N) = ∑ D ∈ effective N, term χ f x D := by
  rw [series,map_sum]
  apply sum_congr rfl
  intro D _
  change eval₂ f x (C (mass χ D) * X^(deg D).toNat) = _
  rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
  rfl

#print axioms series_degree
end GlobalProof.FF.Kummer.Norm
end
