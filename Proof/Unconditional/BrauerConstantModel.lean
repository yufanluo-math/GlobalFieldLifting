module

public import Unconditional.BrauerConstantSurj
public import GroundTheory.ProfiniteCohomology.GaloisModules.FixedField

@[expose] public section


/-! Construct the constant extension cut out by the chosen global
character. Every nonidentity automorphism acts nontrivially on the
constants. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open IntermediateField GroundTheory.FunctionField GroundTheory.ProfCoh
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 8700
set_option synthInstance.maxHeartbeats 125000

variable (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] [IsFunctionField k K]
    (m : ℕ) [NeZero m]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "S" => LocalClosure.Sep K
local notation "R" => LocalClosure.restriction K
local notation "C" => Multiplicative (ZMod m)

structure ConstantExtension (E : Type) [Field E] [Algebra K E] [Algebra k E] where
  coord : Gal(E/K) ≃* C
  j : E →ₐ[K] Ω
  compat : ∀ (g : Γ) (x : E), j (coord.symm (character k K m g) x) = g (j x)
  faithful : ∀ g : Gal(E/K), (∀ x : E, IsAlgebraic k x → g x = x) → g = 1

omit [IsFunctionField k K] in
theorem finite_root (x : Ω) (hx : x^(Nat.card k ^ m) = x) :
    x ∈ S ∧ IsAlgebraic k x := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let : Fintype k := Fintype.ofFinite k
  let B := FiniteField.Extension k p m
  let : Algebra k S := IntermediateField.algebra' S
  let : IsScalarTower k K S := IntermediateField.isScalarTower S
  let : IsSepClosed S := IsSepClosure.sep_closed K
  let i : B →ₐ[k] S := IsSepClosed.lift
  let j := ((LocalClosure.Sep K).val.restrictScalars k).comp i
  let : Algebra B Ω := j.toRingHom.toAlgebra
  have hc : Nat.card B = Nat.card k ^ m := by
    let : Fintype B := Fintype.ofFinite B
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=k),
      FiniteField.finrank_extension,Nat.card_eq_fintype_card]
  rw [← hc] at hx
  obtain ⟨y,rfl⟩ := GroundTheory.LocalField.mem_range_of_pow_card_eq_self hx
  exact ⟨(i y).property,IsAlgebraic.algHom j (Algebra.IsAlgebraic.isAlgebraic y)⟩

theorem constant_model (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : Algebra k E) (_ : IsScalarTower k K E)
      (_ : FiniteDimensional K E) (_ : IsGalois K E), Nonempty (ConstantExtension k K m E) := by
  let ν := (character k K m).comp (R).symm.toMonoidHom
  have lc : IsLocallyConstant ν :=
    (character_lc k m).comp_continuous (LocalClosure.extension_continuous K)
  have onto := character_onto k K full m
  have surj : Function.Surjective ν := onto.comp (R).symm.surjective
  let U : OpenNormalSubgroup Gal((LocalClosure.Sep K)/K) :=
    { toSubgroup := ν.ker
      isOpen' := lc.isOpen_fiber 1
      isNormal' := inferInstance }
  let E := fixedField (U : Subgroup Gal((LocalClosure.Sep K)/K))
  let : Algebra k (LocalClosure.Sep K) := IntermediateField.algebra' (LocalClosure.Sep K)
  let : IsScalarTower k K (LocalClosure.Sep K) := IntermediateField.isScalarTower (LocalClosure.Sep K)
  let : Algebra k E := IntermediateField.algebra' E
  let : IsScalarTower k K E := IntermediateField.isScalarTower E
  let j : E →ₐ[K] Ω := (LocalClosure.Sep K).val.comp E.val
  let e : Gal(E/K) ≃* C :=
    (quotientEquivGal U).symm.trans (QuotientGroup.quotientKerEquivOfSurjective ν surj)
  have compat (g : Γ) (x : E) : j (e.symm (character k K m g) x) = g (j x) := by
    let a := (R) g
    have he : e.symm (character k K m g) =
        quotientEquivGal U (a : Gal((LocalClosure.Sep K)/K) ⧸ (U : Subgroup _)) := by
      apply e.injective
      rw [e.apply_symm_apply]
      unfold e
      rw [MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
      change character k K m g = character k K m ((R).symm ((R) g))
      rw [(R).symm_apply_apply]
    rw [he]
    exact congrArg (LocalClosure.Sep K).val (quotientEquivGal_mk_apply U a x) |>.trans
      ((LocalClosure.extension_apply K a x.val).symm.trans (by unfold a; rw [(R).symm_apply_apply]; rfl))
  refine ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,
    finiteDimensional_fixedField_openNormalSubgroup U,isGalois_fixedField_openNormalSubgroup U,
    ⟨e,j,compat,?_⟩⟩
  intro g hg
  obtain ⟨t,ht⟩ := onto (e g)
  have fix (x : Ω) (hx : x^(Nat.card k ^ m) = x) : t x = x := by
    obtain ⟨hs,ha⟩ := finite_root k K m x hx
    let y : LocalClosure.Sep K := ⟨x,hs⟩
    have hy : y ∈ E := by
      apply (mem_fixedField_iff _ _).mpr
      intro σ hσ
      have hfix := (constant_character k K m).choose_spec.2.2.2 ((R).symm σ) hσ x hx
      exact Subtype.ext ((LocalClosure.extension_apply K σ y).symm.trans hfix)
    let z : E := ⟨y,hy⟩
    have za : IsAlgebraic k z :=
      (isAlgebraic_algHom_iff (j.restrictScalars k) j.injective).mp ha
    have q := compat t z
    rw [ht,e.symm_apply_apply,hg z za] at q
    exact q.symm
  have ht' : character k K m t = 1 := by
    have h := (constant_character k K m).choose_spec.2.2.1 t 0
      (fun x hx => by rw [pow_zero,pow_one,fix x hx])
    rw [Nat.cast_zero] at h
    exact h
  exact e.injective (ht.symm.trans (ht'.trans (map_one e).symm))

#print axioms constant_model
end GlobalProof.FF.Brauer
end
