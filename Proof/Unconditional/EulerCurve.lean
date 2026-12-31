module

public import Unconditional.EulerSlow
public import Unconditional.EulerSplit
public import Unconditional.EulerEnlarge
public import Unconditional.BrauerFull
public import Unconditional.TsenQuotient
public import Unconditional.ExtensionBridge

@[expose] public section


/-!
# The Euler inequality from constant extensions

For every finite p-primary Galois module over a global function field
of characteristic different from p, the numbers of crossed
homomorphisms on the successive constant kernels are uniformly
bounded. This implies finiteness of H¹ and the Euler inequality
#H¹ ≤ #H² · #H⁰ whenever H² is finite.
-/

noncomputable section
namespace GlobalProof.FF.EulerGrowth
open GroundTheory.FunctionField Module
set_option maxRecDepth 14000
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "Y" => GlobalProof.FF.places K

open GroundTheory.FunctionField.Divisor

variable (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
    {p : ℕ} [Fact p.Prime]

include F₀ in
theorem slow_of_full (F : Type) [Field F] [Finite F] [Algebra F K] [IsFunctionField F K]
    (full : ∀ x : K, IsAlgebraic F x → x ∈ Set.range (algebraMap F K))
    (cross : Cross K p) : SlowTower K p := by
  intro S hn T j fin kill
  obtain ⟨L,fd,⟨ζ,hζ⟩,ht⟩ := splitting cross S T fin
  letI : IsFunctionField F L := Tsen.finite_extension F K L
  obtain ⟨g,hg⟩ := genus_uniform F L
  obtain ⟨s,hs⟩ := support_uniform F L S
  obtain ⟨v,_⟩ := hn
  let a := base v
  obtain ⟨σ,hf⟩ := arithmetic_frobenius F₀ a
  obtain ⟨n,hpos,hfix⟩ := fixes_power L σ.val
  let c := finrank K L * (intrinsicPrime F a.v).deg * n
  let A := Nat.card T.M ^ c * (classBound p g s + 1) ^ Nat.card T.M
  refine ⟨A+1,Nat.succ_pos A,?_⟩
  intro b
  let m := p^b
  haveI : NeZero m := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨q,lc,onto,hq⟩ := character_layer F F₀ full S m
  obtain ⟨y,hy⟩ := onto (Multiplicative.ofAdd 1)
  refine ⟨q,lc,⟨y,by rw [hy]; rfl⟩,?_⟩
  apply with_extension F F₀ L hf hpos hfix m
  intro M _ hL bd hc k _ _ _ _ _ P hP f comm generate
  letI : IsFunctionField F M := Tsen.finite_extension F K M
  letI : IsFunctionField k M := Count.extend F
  letI : FunctionField F₀ M := Module.Finite.trans K M
  have hgenus := hg k M f generate
  obtain ⟨U,hsU,hu⟩ := hs k M f comm generate
  have hd : finrank K M ≤ c * Nat.card (Multiplicative (ZMod m)) := by
    rw [Nat.card_congr (Multiplicative.toAdd : _ ≃ ZMod m),Nat.card_zmod]
    exact bd
  have hqM (z : Γ) (hz : z ∈ M.fixingSubgroup) : q ((Y).proj S z) = 1 :=
    hq z (fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hz x (hc x hx))
  have htM (z : Γ) (hz : z ∈ M.fixingSubgroup) : T.act ((Y).proj S z) = 1 :=
    ht z ((IntermediateField.mem_fixingSubgroup_iff _ _).mpr
      (fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hz x (hL hx)))
  have hzM := hζ.map_of_injective (IntermediateField.inclusion hL).injective
  have h := layer_count F₀ S T fin kill q onto M (Extension.cross M cross) hzM hP
    hgenus U hsU hu hd hqM htM
  exact ⟨h.1,h.2.trans ((Nat.le_succ A).trans (Nat.le_self_pow (Nat.succ_ne_zero b) _))⟩

include F₀ in
theorem slowTower (cross : Cross K p) : SlowTower K p := by
  apply Brauer.with_constants F₀ K
  intro F _ _ _ _ hf
  exact slow_of_full F₀ F (Brauer.full_constants hf) cross

include F₀ in
theorem lower_curve (cross : Cross K p) (S : Finset (FinPrime K)) (hn : S.Nonempty)
    (T : NewProof.Selmer.Action ℤ ((Y).group S)) (j : ℕ)
    (fin : Finite T.M) (kill : ∀ x : T.M, p^j • x = 0) :
    Finite T.H1 ∧ (Finite T.H2 → Nat.card T.H1 ≤ Nat.card T.H2 * Nat.card T.H0) :=
  lower_global (slowTower F₀ cross) S hn T j fin kill

#print axioms slowTower
#print axioms lower_curve

end GlobalProof.FF.EulerGrowth
end
