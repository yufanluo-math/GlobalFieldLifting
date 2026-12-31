module

public import Unconditional.BrauerRootTrace
public import Unconditional.BrauerScalarZero

@[expose] public section


/-! Local and global consequences of the cyclic presentation of a
root-of-unity valued factor set. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open Normalize NewProof.Moving.Number NewProof.Selmer NewProof.Selmer.Standard
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 940000
set_option synthInstance.maxHeartbeats 110000
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] (c : Cross K p)
    (r : NewProof.Selmer.Number.RootSequence (AlgebraicClosure K) p)
    (k : Type) [Field k] [Finite k] [Algebra k K]
    [GroundTheory.FunctionField.IsFunctionField k K] (m : ℕ) [NeZero m]
    (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "ε" => NewProof.Local.cyclotomic K (AlgebraicClosure K) p

include c k₀ in
theorem root_local_zero (x : Kˣ) (j : ℕ) (w : Γ → Γ → ZMod (p^j))
    (b : Γ → Ωˣ) (lb : IsLocallyConstant b) (bs : ∀ g, IsSeparable K (b g).val)
    (he : ∀ g h, rootFactor r j w g h = cyclicFactor k m x g h *
      (action K Ω g (b h) / b (g*h) * b g)) (v : FinPrime K)
    (hb : Coboundary ((digits j ε).comp (D (base v)).subtype) (fun g h => w g.val h.val)) :
    embed m (((intrinsicPrime k v).ord x.val : ZMod m) * (intrinsicPrime k v).deg) = 0 := by
  have ht := root_trace k₀ (base v) r k m x j w b lb bs he 1
  simp only [one_mul,inv_one,mul_one,symbol_eval] at ht
  exact ht.symm.trans (trace_boundary c r k₀ (base v) j _ hb)

include c in
theorem scalar_reciprocity (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
    (geo : GeoSplit k K) (j : ℕ) (w : Γ → Γ → ZMod (p^j))
    (lc : IsLocallyConstant (Function.uncurry w)) (hw : Closed (digits j ε) w)
    {V : Type} [Fintype V] (a : V → Point K) (hi : Function.Injective (fun i => (a i).v))
    (f : V → Γ)
    (out : ∀ v : FinPrime K, v ∉ Set.range (fun i => (a i).v) →
      Coboundary ((digits j ε).comp (D (base v)).subtype) (fun g h => w g.val h.val)) :
    ∑ i, Normalize.trace (actualModel k₀) r (invariants (actualModel k₀)) (a i) (f i)
      (fun g h => embed (p^j) (w (f i*g.val*(f i)⁻¹) (f i*h.val*(f i)⁻¹))) = 0 := by
  obtain ⟨n,hn,x,b,lb,bs,he⟩ := root_cyclic c r k full geo j w lc hw
  have cut (v : FinPrime K) (hv : v ∉ Set.range (fun i => (a i).v)) :
      symbol k n k₀ x (base v) 1 = 0 := by
    rw [symbol_eval]
    exact root_local_zero c r k n k₀ x j w b lb bs he v (out v hv)
  refine Eq.trans ?_ (reciprocity k n k₀ x a hi f cut)
  apply Finset.sum_congr rfl
  intro i _
  exact root_trace k₀ (a i) r k n x j w b lb bs he (f i)

#print axioms root_local_zero
#print axioms scalar_reciprocity
end GlobalProof.FF.Brauer
end
