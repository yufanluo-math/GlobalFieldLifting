module

public import Unconditional.FrobPoint
public import Unconditional.FrobSections

@[expose] public section


/-! Counting geometric zeros with the degree of the pole divisor. -/
noncomputable section
namespace GlobalProof.FF.Count
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor IsLocalRing
open scoped Classical
variable {C E : Type} [Field C] [Field E] [Algebra C E] [IsFunctionField C E]

theorem above (S : Finset (Place C E)) :
    ∃ T : Finset (Geom C E), T.card ≤ ∑ v ∈ S, v.deg ∧
      ∀ x : Geom C E, x.1 ∈ S → x ∈ T := by
  letI (v : Place C E) : Fintype (v.ResidueField →ₐ[C] AlgebraicClosure C) := Fintype.ofFinite _
  refine ⟨S.sigma (fun v => (Finset.univ : Finset (v.ResidueField →ₐ[C] AlgebraicClosure C))), ?_,
    fun x hx => Finset.mem_sigma.mpr ⟨hx, Finset.mem_univ _⟩⟩
  rw [Finset.card_sigma]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact card_algHom_le_finrank C v.ResidueField (AlgebraicClosure C)

theorem poles (b : E) :
    {x : Geom C E | b ∉ x.1.ring}.Finite := by
  obtain ⟨S,-,hS⟩ := above (Place.finite_ord_ne_zero (k:=C) b).toFinset
  refine (Finset.finite_toSet S).subset fun x h => hS x (Set.Finite.mem_toFinset _ |>.mpr ?_)
  have hb : b ≠ 0 := fun he => h (he ▸ zero_mem _)
  exact fun hz => h ((x.1.ord_nonneg_iff hb).mp (le_of_eq (Eq.symm hz)))

theorem zeros {b : E} (hb : b ≠ 0) {D : Divisor C E} (hD : 0 ≤ D) (h : b ∈ L D) :
    ∃ S : Finset (Geom C E), (S.card : ℤ) ≤ deg D ∧
      ∀ x : Geom C E, b ∈ x.1.ring.nonunits → x ∈ S := by
  let A := divisor b + D
  have hA : 0 ≤ A := (mem_L_iff_le hb).mp h
  have hpos (v : Place C E) : 0 ≤ D v := by simpa using Finsupp.le_def.mp hD v
  obtain ⟨S,hS,cover⟩ := above A.support
  refine ⟨S,?_,fun x hx => cover x ?_⟩
  · have hdeg : deg A = deg D := by simp [A,deg_divisor]
    rw [← hdeg, deg_eq_sum]
    apply le_trans (Int.ofNat_le.mpr hS)
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have ha : 0 ≤ A v := by simpa using Finsupp.le_def.mp hA v
    have hn := Finsupp.mem_support_iff.mp hv
    exact le_mul_of_one_le_left (Int.natCast_nonneg _) (show 1 ≤ A v by omega)
  · have ho := (x.1.ord_pos_iff hb).mpr (x.1.ring.mem_nonunits_iff.mp hx)
    apply Finsupp.mem_support_iff.mpr
    exact (add_pos_of_pos_of_nonneg ho (hpos x.1)).ne'

def Matches (v : ValuationSubring E) (g : E → E) (q : ℕ) : Prop :=
  ∀ b ∈ v, g b - b^q ∈ v.nonunits

omit [IsFunctionField C E] in
theorem aux_zero {I : Type} [Fintype I] (ℓ r n : ℕ) [Fact ℓ.Prime] [CharP E ℓ]
    (g : E ≃+* E) (x : Geom C E) (y c : I → E)
    (h : ∑ i, y i * c i ^ (ℓ^r) = 0)
    (hy : ∀ i, y i ∈ x.1.ring) (hc : ∀ i, g (c i) ∈ x.1.ring)
    (matchg : Matches x.1.ring g (ℓ^(n+r))) :
    ∑ i, g (c i) * y i ^ (ℓ^n) ∈ x.1.ring.nonunits := by
  let w := x.1.ring
  let b : E := ∑ i, g (c i) * y i ^ (ℓ^n)
  have hpow : b^(ℓ^r) = ∑ i, y i ^ (ℓ^(n+r)) * g (c i) ^ (ℓ^r) := by
    change iterateFrobenius E ℓ r b = _
    rw [show b = _ from rfl, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, mul_comm]
  have hg : ∑ i, g (y i) * g (c i) ^ (ℓ^r) = 0 := by
    simpa only [map_sum, map_mul, map_pow, map_zero] using congrArg g h
  have hdiff : (0:E) - b^(ℓ^r) ∈ w.nonunits := by
    rw [hpow, ← hg, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => ?_
    rw [← sub_mul]
    exact Prolong.small_mul (matchg _ (hy i)) (pow_mem (hc i) _)
  have hbp : b^(ℓ^r) ∈ w.nonunits := by
    simpa only [sub_sub_cancel] using sub_mem (zero_mem w.nonunits) hdiff
  rw [w.mem_nonunits_iff, map_pow] at hbp
  exact w.mem_nonunits_iff.mpr (lt_of_not_ge fun hle => hbp.not_ge (one_le_pow₀ hle))

#print axioms zeros
#print axioms aux_zero
end GlobalProof.FF.Count
end
