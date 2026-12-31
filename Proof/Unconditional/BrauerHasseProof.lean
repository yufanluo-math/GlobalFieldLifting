module

public import Unconditional.BrauerNormExists
public import Unconditional.BrauerHasse
public import Unconditional.TsenQuotient
public import Unconditional.TsenCarry

@[expose] public section


/-! The scalar Hasse input, proved for the full field of constants.
The splitting cochain is a partial norm of an element of the finite
separable constant extension, so all values are separable over K. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.FunctionField NewProof.Moving.Number NewProof.Temporary.PT
set_option Elab.async false
set_option maxRecDepth 8700
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 118000

variable {K : Type} [Field K] (k : Type) [Field k] [Finite k]
    [Algebra k K] [IsFunctionField k K]
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
include k₀

theorem hasse (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K)) : Hasse k K := by
  intro m hm x h
  obtain ⟨E,_,_,_,_,_,_,⟨M⟩⟩ := constant_model k K m full
  let : IsFunctionField k E := Tsen.finite_extension k K E
  let : Infinite (RatFunc k₀) := RatFunc.transcendental_X.infinite
  let : Infinite K := Infinite.of_injective (algebraMap (RatFunc k₀) K)
    (algebraMap (RatFunc k₀) K).injective
  obtain ⟨y,hy,hn⟩ := M.norm_exists k₀ full x h
  let ν := character k K m
  obtain ⟨t,ht⟩ : ∃ t, ν t = Multiplicative.ofAdd 1 :=
    character_onto k K full m (Multiplicative.ofAdd 1)
  let u : Ωˣ := Units.mk0 (M.j y) ((map_ne_zero M.j).mpr hy)
  have hp (n : ℕ) : (Tsen.partialNorm t u n).val = M.j (∏ i ∈ Finset.range n, (M.frob ^ i) y) := by
    rw [Tsen.partialNorm,Units.coe_prod,map_prod]
    apply Finset.prod_congr rfl
    intro i _
    change (t ^ i) (M.j y) = M.j ((M.frob ^ i) y)
    rw [← M.compat,map_pow,show character k K m t = Multiplicative.ofAdd 1 from ht,map_pow]
    rfl
  have fixed (g : Γ) (hg : ν g = 1) : g • u = u := by
    apply Units.ext
    change g (M.j y) = M.j y
    rw [← M.compat,show character k K m g = 1 from hg,map_one]
    rfl
  have he : Tsen.partialNorm t u m = Units.map (algebraMap K Ω) x := by
    apply Units.ext
    rw [hp,hn,M.j.commutes]
    rfl
  let b := fun g : Γ => Tsen.partialNorm t u (ν g).toAdd.val
  refine ⟨b,(character_lc k m).comp (fun z => Tsen.partialNorm t u z.toAdd.val),?_,?_⟩
  · intro g
    unfold b
    rw [hp]
    exact IsSeparable.map M.j M.j.injective (Algebra.IsSeparable.isSeparable K _)
  · intro g h'
    have H := Tsen.carry_formula ν t ht u fixed g h'
    rw [he] at H
    refine H.trans ?_
    change b g * (g • b h') / b (g*h') = (g • b h') / b (g*h') * b g
    rw [mul_div_assoc,mul_comm]

#print axioms hasse
end GlobalProof.FF.Brauer
end
