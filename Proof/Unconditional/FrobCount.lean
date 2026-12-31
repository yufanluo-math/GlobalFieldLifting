module

public import Unconditional.FrobUpper
public import Unconditional.FrobOrbit

@[expose] public section


/-!
# Every member of the Frobenius coset occurs

For each full-period value of the rational parameter we have an orbit
of size d. If one member of the coset never occurs, the other d-1 members
would account for all these points. Taking the auxiliary power m large
makes the coefficient in the upper estimate strictly smaller than d.
-/
noncomputable section
namespace GlobalProof.FF.Count
open GroundTheory.FunctionField
open scoped Classical

private theorem mismatch (M Q d a b e s u z : ℕ) (hd : z + 1 = d)
    (hl : M * Q ≤ s + Q) (ho : s*d ≤ u + b*d)
    (hu : u ≤ a + z*((M+e)*Q))
    (hm : d + d*e < M) (hq : a + b*d < Q) : False := by
  have hl' := Nat.mul_le_mul_right d hl
  have h1 := Nat.mul_le_mul_right Q (show d + d*e + 1 ≤ M from hm)
  have h2 : (z+1)*((M+e)*Q) = d*((M+e)*Q) := by rw [hd]
  nlinarith

variable {C E I : Type} [Field C] [Finite C] [Field E] [Algebra C E] [IsFunctionField C E]
    [Finite I]

set_option maxHeartbeats 1500000 in
theorem count (ℓ : ℕ) [Fact ℓ.Prime] [CharP C ℓ] [CharP E ℓ]
    (hc : algebraicClosure C E = ⊥)
    (g : I → E ≃+* E) (hg : Function.Injective g) (hf : ∀ i, Fixes C (g i))
    {t : E} (ht : Transcendental C t) (htg : ∀ i, g i t = t)
    (σ : I → E ≃+* E) (i₀ : I)
    (cover : ∀ N : ℕ, ∃ m ≥ N, ∀ x : Geom C E, t ∈ x.1.ring →
      Full ℓ m (atPoint x t) → ∃ i, Matches x.1.ring (σ i) (ℓ^m)) (N : ℕ) :
    ∃ m ≥ N, ∃ x : Geom C E, t ∈ x.1.ring ∧ Full ℓ m (atPoint x t) ∧
      Matches x.1.ring (σ i₀) (ℓ^m) := by
  letI : Fintype I := Fintype.ofFinite I
  letI : CharP (AlgebraicClosure C) ℓ := charP_of_injective_ringHom
    (algebraMap C (AlgebraicClosure C)).injective ℓ
  obtain ⟨b,ho⟩ := orbit g hg hf ht htg
  obtain ⟨v⟩ := Place.nonempty (k:=C) (K:=E)
  let d := Nat.card I
  let e := genus C E + v.deg
  let r := d + d*e
  have hℓ := (Fact.out : Nat.Prime ℓ).one_lt
  have hm : d + d*e < ℓ^r := Nat.lt_pow_self hℓ
  choose B L h using fun i => upper ℓ r hc v (σ i)
  let J := Finset.univ.erase i₀
  let a := ∑ i ∈ J, B i
  let l := ∑ i, L i
  obtain ⟨m,hm',hcov⟩ := cover (N + (r+1) + r + l + (a + b*d))
  let n := m - r
  have hn : n + r = m := by omega
  have hq : a + b*d < ℓ^n := lt_of_le_of_lt (by omega : a + b*d ≤ n) (Nat.lt_pow_self hℓ)
  have hmin (i) : L i ≤ n :=
    (Finset.single_le_sum (f:=L) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (show l ≤ n by omega)
  choose S hS hmem using fun i => h i n (hmin i)
  obtain ⟨s,hs,full⟩ := many_full (AlgebraicClosure C) ℓ n r (by omega)
  let T := J.biUnion S
  have hu : T.card ≤ a + J.card*((ℓ^r+e)*ℓ^n) := by
    refine Finset.card_biUnion_le.trans ?_
    have hu' := Finset.sum_le_sum (s:=J) (fun i _ => hS i)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hu'
    exact hu'
  refine ⟨m,by omega,?_⟩
  by_contra! hno
  have ho' : s.card * d ≤ T.card + b*d := by
    apply ho
    intro x hx ha
    have hfull := full _ ha
    rw [hn] at hfull
    obtain ⟨i,hi⟩ := hcov x hx hfull
    have hne : i ≠ i₀ := fun he => hno x hx hfull (he ▸ hi)
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩,
      hmem i x (by rw [hn]; exact hi)⟩
  have hd : J.card + 1 = d := by
    rw [Finset.card_erase_add_one (Finset.mem_univ i₀), Finset.card_univ, ← Nat.card_eq_fintype_card]
  rw [pow_add,mul_comm] at hs
  exact mismatch _ _ _ _ _ _ _ _ _ hd hs ho' hu hm hq

#print axioms count
end GlobalProof.FF.Count
end
