module

public import Unconditional.BrauerInput
public import Unconditional.BrauerConstantSurj
public import Unconditional.BrauerSepCyclic

@[expose] public section


/-! A scalar global cocycle gives a multiplicative factor set with
constant values. After passing to the separable closure it admits
a cyclic representative over the full constant field. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Normalize NewProof.Moving.Number NewProof.Selmer NewProof.Selmer.Standard
open Polynomial
set_option maxRecDepth 10000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 115000
set_option Elab.async false
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (c : Cross K p)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

theorem root_eq (j : ℕ) (x : ZMod (p^j)) :
    ((roots (r.primitive j) x).toMul).val = r.read (embed (p^j) x) := by
  rw [roots_val,NewProof.Selmer.Number.RootSequence.read,
    rootCoordinate_embed r.val r.primitive r.step]

theorem root_alg (k : Type) [Field k] [Algebra k K] (j : ℕ) (x : ZMod (p^j)) :
    IsAlgebraic k ((roots (r.primitive j) x).toMul).val := by
  rw [roots_val]
  have hi : IsIntegral k (r.val j) :=
    ⟨X ^ (p^j) - C 1, monic_X_pow_sub_C _ (NeZero.ne (p^j)), by
      simp [(r.primitive j).pow_eq_one]⟩
  exact (hi.pow _).isAlgebraic

include c in
theorem root_sep (j : ℕ) (x : ZMod (p^j)) :
    IsSeparable K ((roots (r.primitive j) x).toMul).val := by
  have h : (p : K) ≠ 0 := fun t => c.ne (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) t)
  have hn : ((p^j : ℕ) : K) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero _ h
  have he : ((roots (r.primitive j) x).toMul).val ^ (p^j) = 1 := by
    rw [roots_val,← pow_mul,mul_comm,pow_mul,(r.primitive j).pow_eq_one,one_pow]
  apply Polynomial.Separable.of_dvd (separable_X_pow_sub_C _ hn (one_ne_zero : (1:K) ≠ 0))
  exact minpoly.dvd K _ (by simp [he])

def rootFactor (j : ℕ) (w : Γ → Γ → ZMod (p^j)) : TwoUnits K Ω :=
  fun g h => (roots (r.primitive j) (w g h)).toMul

include c in
theorem rootFactor_closed (j : ℕ) (w : Γ → Γ → ZMod (p^j))
    (lc : IsLocallyConstant (Function.uncurry w)) (hw : Closed (digits j ε) w) :
    rootFactor r j w ∈ brauerCycles K Ω := by
  constructor
  · exact lc.comp (fun x => (roots (r.primitive j) x).toMul)
  intro g h t
  let μ := roots (r.primitive j)
  change (μ (w g h)).toMul * (μ (w (g*h) t)).toMul =
    (g • (μ (w h t)).toMul) * (μ (w g (h*t))).toMul
  have e : g (r.val j) = r.val j ^ ((digits j ε) g).val.val := action_root c r g j
  rw [act_roots (r.primitive j) g _ e]
  exact congrArg Additive.toMul (by
    show μ (w g h) + μ (w (g*h) t) = μ (((digits j ε) g).val * w h t) + μ (w g (h*t))
    rw [← map_add,← map_add,assoc_of_closed hw])

variable (k : Type) [Field k] [Finite k] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K]

include c in
theorem root_cyclic (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
    (geo : GeoSplit k K) (j : ℕ) (w : Γ → Γ → ZMod (p^j))
    (lc : IsLocallyConstant (Function.uncurry w)) (hw : Closed (digits j ε) w) :
    ∃ (m : ℕ) (_ : NeZero m) (x : Kˣ) (a : Γ → Ωˣ), IsLocallyConstant a ∧
      (∀ g, IsSeparable K (a g).val) ∧
      ∀ g h, rootFactor r j w g h = cyclicFactor k m x g h *
        (action K Ω g (a h) / a (g*h) * a g) := by
  let z : brauerCycles K Ω := ⟨rootFactor r j w,rootFactor_closed c r j w lc hw⟩
  obtain ⟨m,hm,b,lb,bs,hb⟩ := finite_split k geo z (fun g h => root_alg r k j (w g h))
  exact ⟨m,hm,sep_cyclic (character k K m) (character_lc k m) (character_onto k K full m)
    z (fun g h => root_sep c r j (w g h)) b lb bs hb⟩

#print axioms root_cyclic
end GlobalProof.FF.Brauer
end
