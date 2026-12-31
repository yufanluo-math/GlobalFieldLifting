module

public import Unconditional.GlobalKummerTwo
public import Unconditional.BrauerRootZero

@[expose] public section


/-!
# Scalar local-to-global reduction

The cyclic representative of a root-valued factor set has zero
weighted valuation at every prime when the class vanishes locally.
The only remaining norm assertion concerns constant extensions.
After splitting that representative, combine the two cochains and
apply Kummer injectivity in the algebraic closure.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open Normalize GlobalProof.FF.Brauer NewProof.Moving.Number NewProof.Selmer NewProof.Selmer.Standard
set_option maxHeartbeats 1650000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 155000
set_option Elab.async false

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (c : Cross K p)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

include c r in
theorem digits_one {ζ : K} (hz : IsPrimitiveRoot ζ p) (g : Γ) :
    (digits 1 ε) g = 1 := by
  have h : r.val 1 ^ p = 1 := by simpa only [pow_one] using (r.primitive 1).pow_eq_one
  obtain ⟨i,_,hi⟩ := (hz.map_of_injective (algebraMap K Ω).injective).eq_pow_of_pow_eq_one h
  have hg : g (r.val 1) = r.val 1 := by rw [← hi,map_pow,g.commutes]
  have act : g (r.val 1) = r.val 1 ^ ((digits 1 ε) g).val.val := action_root c r g 1
  apply Units.ext
  apply ZMod.val_injective
  apply (r.primitive 1).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← act,hg,Units.val_one,ZMod.val_one'' (by rw [pow_one]; exact (Fact.out : p.Prime).one_lt.ne'),
    pow_one]

variable (k : Type) [Field k] [Finite k] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K]
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]

include c r k₀ in
theorem global_boundary (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
    (geo : GeoSplit k K) (hs : Hasse k K) (j : ℕ) (w : Γ → Γ → ZMod (p^j))
    (lc : IsLocallyConstant (Function.uncurry w)) (hw : Closed (digits j ε) w)
    (loc : ∀ v : FinPrime K, Coboundary ((digits j ε).comp (D (base v)).subtype)
      (fun g h => w g.val h.val)) : Coboundary (digits j ε) w := by
  obtain ⟨m,hm,x,a,la,sa,ha⟩ := root_cyclic c r k full geo j w lc hw
  obtain ⟨b,lb,_,hb⟩ := hs m x
    (fun v => root_local_zero c r k m k₀ x j w a la sa ha v (loc v))
  have he (g h : Γ) : (roots (r.primitive j) (w g h)).toMul =
      (g • (b*a) h) / (b*a) (g*h) * (b*a) g := by
    change rootFactor r j w g h = action K Ω g ((b*a) h) / (b*a) (g*h) * (b*a) g
    rw [ha,hb]
    simp only [Pi.mul_apply,map_mul,div_eq_mul_inv,mul_inv]
    ac_rfl
  obtain ⟨d,ld,hd⟩ := kummer_exact_closure (F := K) (r.primitive j) (digits j ε)
    (fun g => action_root c r g j) w (b*a) (lb.mul la) he
  exact ⟨d,ld,fun g h => (hd g h).symm⟩

#print axioms digits_one
#print axioms global_boundary
end GlobalProof.FF.Kummer
end
