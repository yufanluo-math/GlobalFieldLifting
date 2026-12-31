module

public import Unconditional.BrauerConstantSurj
public import GlobalProof.NormalizeDegree
public import GlobalProof.Chebo

@[expose] public section


/-!
# The cyclic quotient from the constant field and powers of Frobenius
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

variable (F : Type) [Field F] [Finite F] [Algebra F K] [IsFunctionField F K]
    (F₀ : Type) [Field F₀] [Finite F₀] [Algebra (RatFunc F₀) K] [FunctionField F₀ K]

include F₀ in
theorem character_layer
    (full : ∀ x : K, IsAlgebraic F x → x ∈ Set.range (algebraMap F K))
    (S : Finset (FinPrime K)) (m : ℕ) [NeZero m] :
    ∃ q : (Y).group S →* Multiplicative (ZMod m),
      IsLocallyConstant q ∧ Function.Surjective q ∧
      ∀ g : Γ, (∀ x : Ω, x^(Nat.card F ^ m) = x → g x = x) → q ((Y).proj S g) = 1 := by
  let χ := Brauer.character F K m
  have lc := Brauer.character_lc F (K:=K) m
  have h : (Y).Supported S χ := by
    intro v _ x hx
    let C := (actualModel F₀ (base v)).comparison
    have e : (χ (C.e (C.e.symm x)).val).toAdd =
        (intrinsicPrime F (base v).v).deg * Normalize.deg _ _ m (C.e.symm x) :=
      (Brauer.constant_character F K m).choose_spec.2.1 C _
    rw [C.e.apply_symm_apply,Normalize.deg_zero _ _ (Normalize.inertia_degree C F₀ x hx),
      mul_zero] at e
    exact e
  refine ⟨(Y).descend S χ (lc.isClosed_fiber 1) h, (Y).descend_lc S χ lc h,?_,?_⟩
  · intro y
    obtain ⟨g,hg⟩ := Brauer.character_onto F K full m y
    exact ⟨(Y).proj S g,hg⟩
  · intro g hg
    change (Brauer.constant_character F K m).choose g = 1
    have eq := (Brauer.constant_character F K m).choose_spec.2.2.1 g 0 (by
      simpa only [pow_zero,pow_one] using hg)
    simpa only [Nat.cast_zero,ofAdd_zero] using eq

include F₀ in
theorem fixes_constants {a : Point K} {σ : D a} (hf : ArithmeticFrobenius a σ)
    (t N : ℕ) [NeZero N] (hn : N = (intrinsicPrime F a.v).deg * t)
    (x : Ω) (hx : x^(Nat.card F ^ N) = x) : (σ.val ^ t) x = x := by
  let χ := Brauer.character F K N
  let C := (actualModel F₀ a).comparison
  have e : (χ (C.e (C.e.symm σ)).val).toAdd =
      (intrinsicPrime F a.v).deg * Normalize.deg _ _ N (C.e.symm σ) :=
    (Brauer.constant_character F K N).choose_spec.2.1 C _
  rw [C.e.apply_symm_apply,Normalize.deg_frob _ _ (Normalize.frobenius_degree C F₀ σ hf),
    mul_one] at e
  have h : χ (σ.val ^ t) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [map_pow,toAdd_pow,e,nsmul_eq_mul,mul_comm,← Nat.cast_mul,← hn,
      ZMod.natCast_self,toAdd_one]
  exact (Brauer.constant_character F K N).choose_spec.2.2.2 _ h x hx

#print axioms character_layer
#print axioms fixes_constants

end GlobalProof.FF.EulerGrowth
end
