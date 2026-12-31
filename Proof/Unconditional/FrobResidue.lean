module

public import Unconditional.FrobOrbit

@[expose] public section


/-! Reading the period on the rational subfield and on a field fixed by Frobenius. -/
noncomputable section
namespace GlobalProof.FF.Count
open GroundTheory.FunctionField IsLocalRing Polynomial
open scoped Classical

variable {C E F K B : Type} [Field C] [Field E] [Field F] [Field K] [Field B]
    [Algebra C E] {ℓ n : ℕ} [Fact ℓ.Prime]

theorem rational_fixed [CharP B ℓ] (v : ValuationSubring (RatFunc F)) (φ : v →+* B)
    (ht : RatFunc.X ∈ v) (hc : ∀ a : F, RatFunc.C a ∈ v)
    (he : (φ ⟨RatFunc.X,ht⟩)^(ℓ^n) = φ ⟨RatFunc.X,ht⟩)
    (hf : ∀ a, (φ ⟨RatFunc.C a,hc a⟩)^(ℓ^n) = φ ⟨RatFunc.C a,hc a⟩) :
    ∀ z : v, φ z ^ (ℓ^n) = φ z := by
  let j := algebraMap F[X] (RatFunc F)
  have hm (P : F[X]) : j P ∈ v := by
    induction P using Polynomial.induction_on' with
    | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact mul_mem (hc a) (pow_mem ht _)
  let m : F[X] →+* v := j.codRestrict v hm
  let f := φ.comp m
  let Fr := iterateFrobenius B ℓ n
  have hfr : Fr.comp f = f := Polynomial.ringHom_ext hf he
  intro z
  let a := z.val.num
  let b := z.val.denom
  have eq : f a = φ z * f b := by
    have e : m a = z * m b := by
      apply Subtype.ext
      exact (div_eq_iff (RatFunc.algebraMap_ne_zero z.val.denom_ne_zero)).mp z.val.num_div_denom
    change φ (m a) = φ z * φ (m b)
    rw [e,map_mul]
  have hb : f b ≠ 0 := by
    intro hz
    obtain ⟨u,w,hu⟩ := z.val.isCoprime_num_denom.map f
    change u * f a + w * f b = 1 at hu
    rw [eq,hz,mul_zero,mul_zero,mul_zero,zero_add] at hu
    exact zero_ne_one hu
  have hp (P : F[X]) : Fr (f P) = f P := DFunLike.congr_fun hfr P
  change Fr (φ z) = φ z
  exact mul_right_cancel₀ hb (by rw [← hp b,← map_mul,← eq,hp,hp,eq])

variable [Finite C] [IsFunctionField C E]

theorem residue_map (x : Geom C E) (i : K →+* E) :
    Finite (ResidueField (x.1.ring.comap i)) ∧
    ∃ θ : ResidueField (x.1.ring.comap i) →+* AlgebraicClosure C,
      ∀ b : x.1.ring.comap i, θ (residue _ b) = atPoint x (i b.val) := by
  let v := x.1.ring.comap i
  let j : v →+* x.1.ring := (i.comp v.subtype).codRestrict x.1.ring fun b => b.property
  haveI : IsLocalHom j := by
    constructor
    intro a ha
    apply notMem_maximalIdeal.mp
    intro hm
    apply notMem_maximalIdeal.mpr ha
    apply ValuationSubring.coe_mem_nonunits_iff.mp
    exact (Prolong.small_comap (w:=x.1.ring) i a.val).mp
      (ValuationSubring.coe_mem_nonunits_iff.mpr hm)
  haveI : Finite x.1.ResidueField := Module.finite_of_finite C
  refine ⟨Finite.of_injective _ (ResidueField.map j).injective,
    x.2.toRingHom.comp (ResidueField.map j), ?_⟩
  intro b
  rw [RingHom.comp_apply, ResidueField.map_residue, atPoint_apply x
    (show i b.val ∈ x.1.ring from b.property)]
  rfl

theorem comap_ne_top [Infinite K] (x : Geom C E) (i : K →+* E) :
    x.1.ring.comap i ≠ ⊤ := by
  obtain ⟨h,-⟩ := residue_map x i
  intro he
  rw [he] at h
  let W := (⊤ : ValuationSubring K)
  let f : K →+* ResidueField W := (residue W).comp
    ((RingHom.id K).codRestrict W fun b => ValuationSubring.mem_top b)
  haveI : Finite K := Finite.of_injective f f.injective
  exact _root_.not_finite K

variable [CharP C ℓ]

theorem rational_norm (x : Geom C E) (i : RatFunc F →+* E) (hn : 0 < n)
    (ht : i RatFunc.X ∈ x.1.ring) (he : Full ℓ n (atPoint x (i RatFunc.X)))
    (hf : ∀ a : F, i (RatFunc.C a) ∈ x.1.ring ∧
      (atPoint x (i (RatFunc.C a)))^(ℓ^n) = atPoint x (i (RatFunc.C a))) :
    Nat.card (ResidueField (x.1.ring.comap i)) = ℓ^n := by
  obtain ⟨h,θ,hθ⟩ := residue_map x i
  let v := x.1.ring.comap i
  let φ := θ.comp (residue v)
  let t : v := ⟨RatFunc.X,ht⟩
  have he' : Full ℓ n (φ t) := (hθ t).symm ▸ he
  refine card_of_full ℓ hn θ he' ?_
  have hv := rational_fixed v φ ht (fun a => (hf a).1) he'.1
    (fun a => by rw [show φ _ = _ from hθ _]; exact (hf a).2)
  intro z
  obtain ⟨b,rfl⟩ := residue_surjective z
  exact hv b

theorem fixed_norm (x : Geom C E) (i : K →+* E) (hn : 0 < n)
    (t : K) (ht : i t ∈ x.1.ring) (he : Full ℓ n (atPoint x (i t)))
    (g : E → E) (hg : Matches x.1.ring g (ℓ^n)) (fix : ∀ b, g (i b) = i b) :
    Nat.card (ResidueField (x.1.ring.comap i)) = ℓ^n := by
  obtain ⟨h,θ,hθ⟩ := residue_map x i
  let v := x.1.ring.comap i
  let z : v := ⟨t,ht⟩
  have he' : Full ℓ n (θ (residue v z)) := by rw [hθ]; exact he
  refine card_of_full ℓ hn θ he' ?_
  intro r
  obtain ⟨b,rfl⟩ := residue_surjective r
  rw [hθ, atPoint_apply x (show i b.val ∈ x.1.ring from b.property), ← map_pow]
  symm
  apply (eval_equal _ _ _).mpr
  have e := hg (i b.val) b.property
  rw [fix] at e
  exact e

#print axioms rational_norm
#print axioms fixed_norm
end GlobalProof.FF.Count
end
