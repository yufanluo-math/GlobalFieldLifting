module

public import GlobalProof.NormalizeBranch
public import GlobalProof.NormalizeSequence
public import Unconditional.BrauerConstantSymbol
public import Unconditional.GlobalKummerRoot

@[expose] public section


/-!
# Unramified Kummer characters have p-divisible valuations

At a prime of residue characteristic different from p, write a p-th
root of the input as a power of a root of a uniformizer times a root
of a unit. Inertia fixes the second factor. A tame generator acts on
the first via the valuation modulo p. The completion used for the
comparison preserves the normalized valuation.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof NewProof.Moving.Number NewProof.Selmer NewProof.Temporary.PT
open GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel Normalize
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem tame_divides {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [Algebra F E] [IsSepClosure F E]
    (hp : (p : 𝓀[F]) ≠ 0) (g : Gal(E/F)) (hg : unramifiedDegree F E g = 1)
    (u v : Eˣ) (hu : ∀ σ : Gal(E/F), σ • (u^p) = u^p)
    (hv : ∀ σ : Gal(E/F), σ • (v^p) = v^p)
    (hn : order F (u^p) = 1) (hζ : IsPrimitiveRoot ((g • u) / u).val p)
    (he : g • v = v) : (p : ℤ) ∣ order F (v^p) := by
  let n := order F (v^p)
  have hh : (v / u^n)^p = v^p / (u^p)^n := by
    rw [div_pow,← zpow_natCast (u^n),← zpow_mul,Int.mul_comm,zpow_mul,zpow_natCast]
  have hf (σ : Gal(E/F)) : σ • (v / u^n)^p = (v / u^n)^p := by
    rw [hh,smul_div',smul_zpow',hu,hv]
  have hz : order F ((v / u^n)^p) = 0 := by
    rw [hh,order_div F _ _ hv hu,hn,mul_one,sub_self]
  have ht := fixesUnit F (v/u^n) hp hf hz g hg
  rw [smul_div',smul_zpow',he] at ht
  have hq : (g • u)^n = u^n := (div_right_inj.mp ht)
  apply (hζ.zpow_eq_one_iff_dvd n).mp
  rw [← Units.val_zpow_eq_zpow_val,div_zpow,hq,div_self',Units.val_one]

variable {K : Type} [Field K] (F₀ : Type) [Field F₀] [Finite F₀]
    [Algebra (RatFunc F₀) K] [FunctionField F₀ K]
local notation "Ω" => AlgebraicClosure K

theorem root_separable (c : Cross K p) {x : Kˣ} {y : Ω}
    (hy : y^p = algebraMap K Ω x.val) : IsSeparable K y := by
  have hp : (p : K) ≠ 0 := fun h =>
    c.ne (CharP.ringChar_of_prime_eq_zero (Fact.out : p.Prime) h)
  apply (Polynomial.separable_X_pow_sub_C _ hp x.ne_zero).of_dvd
  apply minpoly.dvd
  simp [hy]

variable (a : Point K)
local notation "A" => actualModel F₀ a

theorem local_pow (c : Cross K p) (x : Kˣ) {y : Ω} (hy : y^p = algebraMap K Ω x.val)
    (hu : ∀ g : D a, g ∈ I a → g.val y = y) :
    ∃ v : (A).Eˣ, v^p = Brauer.localUnit F₀ a x ∧
      ∀ g : D a, g ∈ I a → (A).comparison.e.symm g • v = v := by
  obtain ⟨b,hb⟩ := actualModel_separable F₀ a y (root_separable c hy)
  have hn : b ≠ 0 := by
    intro h
    rw [h,map_zero] at hb
    exact Kummer.nonzero (Fact.out : p.Prime).pos hy ((map_eq_zero_iff _ (A).comparison.B.injective).mp hb)
  refine ⟨Units.mk0 b hn,?_,?_⟩
  · apply Units.ext
    apply (A).comparison.j.injective
    rw [Units.val_pow_eq_pow_val,Units.val_mk0]
    change (A).comparison.j (b^p) = (A).comparison.j (Brauer.localUnit F₀ a x).val
    rw [map_pow,← hb,← map_pow,hy,Brauer.localUnit_value]
  · intro g hg
    apply Units.ext
    apply (A).comparison.j.injective
    change (A).comparison.j ((A).comparison.e.symm g b) = (A).comparison.j b
    rw [← (A).comparison.comm _ _ _ hb,MulEquiv.apply_symm_apply,hu g hg,hb]

variable (k : Type) [Field k] [Finite k] [Algebra k K] [GroundTheory.FunctionField.IsFunctionField k K]

include F₀ in
theorem order_dvd (c : Cross K p) (x : Kˣ) {y : Ω} (hy : y^p = algebraMap K Ω x.val)
    (hu : ∀ g : D a, g ∈ I a → g.val y = y) :
    (p : ℤ) ∣ (intrinsicPrime k a.v).ord x.val := by
  obtain ⟨v,hv,hg⟩ := local_pow F₀ a c x hy hu
  obtain ⟨r⟩ := rootSequence c
  obtain ⟨M,hm⟩ := normalizedFrame F₀ c (actualModel F₀) r
  obtain ⟨ζ,hζ,_,he⟩ := (A).comparison.root_sequence c r
  obtain ⟨u,hu',hn,ht⟩ := tameRoot (A).comparison r M 1 (he 1).symm (hm a)
  have hp : (p : 𝓀[(A).F]) ≠ 0 := by simpa using residue_ne (A).comparison c 1
  let τ := (A).comparison.e.symm (M.τ a)
  have hz : IsPrimitiveRoot ((τ • u) / u).val p := by
    unfold τ
    rw [ht,roots_one]
    simpa using hζ 1
  rw [pow_one] at hu' hn
  have hf (σ : Gal((A).E/(A).F)) : σ • (v^p) = v^p := by
    rw [hv]
    exact Units.ext (σ.commutes (actualEmbedding F₀ a x.val))
  have h := tame_divides hp τ (inertia_degree (A).comparison F₀ _ (M.mem a)) u v hu' hf hn hz
    (hg _ (M.mem a))
  rwa [hv,Brauer.localUnit_order k] at h

#print axioms order_dvd
end GlobalProof.FF.EulerGrowth
end
