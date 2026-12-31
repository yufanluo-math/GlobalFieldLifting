module

public import Unconditional.FrobZeros

@[expose] public section


/-!
# An elementary upper bound for a Frobenius fibre

Fix m = ℓ^r. At a point where g induces the ℓ^(n+r)-power map, the
relation ∑ yᵢ cᵢ^m = 0 makes ∑ g(cᵢ) yᵢ^(ℓ^n) vanish. After the poles
are counted, the leading coefficient of the bound is m + a constant
independent of g and of r.
-/
noncomputable section
namespace GlobalProof.FF.Count
open GroundTheory.FunctionField GroundTheory.FunctionField.Divisor
open scoped Classical
variable {C E : Type} [Field C] [Finite C] [Field E] [Algebra C E] [IsFunctionField C E]

set_option maxHeartbeats 1200000 in
theorem upper (ℓ r : ℕ) [Fact ℓ.Prime] [CharP C ℓ] [CharP E ℓ]
    (hc : algebraicClosure C E = ⊥) (v : Place C E) (g : E ≃+* E) :
    ∃ B N : ℕ, ∀ n ≥ N, ∃ S : Finset (Geom C E),
      S.card ≤ B + (ℓ^r + (genus C E + v.deg)) * ℓ^n ∧
      ∀ x : Geom C E, Matches x.1.ring g (ℓ^(n+r)) → x ∈ S := by
  obtain ⟨D,y,hD,hd,hy,hm⟩ := sections hc v (ℓ^r)
  obtain ⟨c,⟨i,hi⟩,he⟩ := dependence ℓ r hc hD y hm
  obtain ⟨N,hN⟩ := eventual_ne ℓ hc hy (fun j => g (c j))
    ⟨i, (map_ne_zero_iff g g.injective).mpr hi⟩
  let A : Divisor C E := ∑ j, poleDivisor (g (c j))
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => poleDivisor_nonneg _
  have hAm (j) : g (c j) ∈ L A := by
    have hj : (poleDivisor (g (c j)) : Divisor C E) ≤ A :=
      Finset.single_le_sum (f:=fun k => (poleDivisor (g (c k)) : Divisor C E))
        (fun k _ => poleDivisor_nonneg _) (Finset.mem_univ j)
    exact L_mono hj (valuation_le_exp_poleDivisor _)
  let bad := (Set.finite_iUnion (fun j => (poles (C:=C) (y j)).union
    (poles (C:=C) (g (c j))))).toFinset
  refine ⟨bad.card + (deg A).toNat,N,?_⟩
  intro n hn
  have hh : ∑ j, g (c j) * y j ^ (ℓ^n) ∈ L (A + (ℓ^n) • D) :=
    (L _).sum_mem fun j _ => mulPow (hAm j) (hm j) _
  obtain ⟨S,hs,cov⟩ := zeros (hN n hn) (add_nonneg hA (nsmul_nonneg hD _)) hh
  refine ⟨bad ∪ S, (Finset.card_union_le _ _).trans ?_, ?_⟩
  · rw [map_add, map_nsmul, nsmul_eq_mul] at hs
    have hb := mul_le_mul_of_nonneg_right hd (Int.natCast_nonneg (ℓ^n))
    zify
    have ha := Int.self_le_toNat (deg A)
    push_cast at *
    nlinarith
  · intro x hx
    apply Finset.mem_union.mpr
    by_cases h : x ∈ bad
    · exact Or.inl h
    have good (j) : y j ∈ x.1.ring ∧ g (c j) ∈ x.1.ring := by
      by_contra! h'
      apply h
      exact (Set.Finite.mem_toFinset _).mpr (Set.mem_iUnion.mpr
        ⟨j,or_iff_not_imp_left.mpr fun hn' => h' (not_not.mp hn')⟩)
    exact Or.inr (cov x (aux_zero ℓ r n g x y c he (fun j => (good j).1)
      (fun j => (good j).2) hx))

#print axioms upper
end GlobalProof.FF.Count
end
