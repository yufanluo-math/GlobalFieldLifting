module

public import MarkedRootAbsoluteTamePlan433
public import HomDeterminedByOriginalTameMarks433
public import MarkedToralAbsoluteWildFactor433

@[expose] public section


/-! Realize finite tame data directly on the absolute Galois group of
a local field. The coordinate on the inertia kernel uses the chosen
generator and the actual residue cardinality. -/
noncomputable section
namespace LiftingAudit.NumberField.SelmerOriginalPrime
open GroundTheory.LocalField GroundTheory.ProfCoh GroundTheory.LocalField.Abstract ValuativeRel
open scoped GroundTheory.LocalField.Abstract
set_option Elab.async false
set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option maxRecDepth 2700

variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
local notation "G" => Gal(Ω/F)
local notation "W" => wildInertiaGroup F Ω
local notation "q" => QuotientGroup.mk' W
local notation "deg" => markedToralTameDegree433 (K := F) («Ω» := Ω)
variable (φ τ : G) (hφ : unramifiedDegree F Ω φ = Multiplicative.ofAdd 1)
    (hτ : τ ∈ inertiaGroup F Ω) (gen : MarkedToralOriginalTameGenerator433 τ)

include hφ hτ gen in
theorem mainNumberFourTameUnique433 {H : Type} [Group H] (P Q : G →* H)
    (lP : IsLocallyConstant P) (lQ : IsLocallyConstant Q)
    (wP : ∀ g ∈ W, P g = 1) (wQ : ∀ g ∈ W, Q g = 1)
    (fr : P φ = Q φ) (it : P τ = Q τ) : P = Q := by
  let : TopologicalSpace H := ⊥
  let : DiscreteTopology H := ⟨rfl⟩
  exact homDeterminedByOriginalTameMarks433 φ τ hφ hτ gen P Q lP.continuous lQ.continuous
    wP wQ fr it

theorem mainNumberFourTameWild433 (p : ℕ) [Fact p.Prime] (hp : (p : 𝓀[F]) ≠ 0)
    {H : Type} [Group H] (P : G →* H) (lP : IsLocallyConstant P)
    (pow : ∀ g, ∃ m : ℕ, P g ^ (p^m) = 1) : ∀ g ∈ W, P g = 1 := by
  have cop : p.Coprime (ringChar 𝓀[F]) :=
    ((Nat.Prime.coprime_iff_not_dvd (CharP.char_is_prime 𝓀[F] _)).mpr
      fun dvd => hp ((CharP.cast_eq_zero_iff 𝓀[F] _ _).mpr dvd)).symm
  exact fun _ h => markedToral_wildInKernelOfPrimaryQuotient433 p P lP cop pow h

variable [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]

include hφ hτ gen in
theorem mainNumberFourTameRealize433 {H : Type} [Group H] [Finite H] (X Y : H)
    (n : ℕ+) (hn : ((n : ℕ) : 𝓀[F]) ≠ 0) (order : Y^(n : ℕ) = 1)
    (relation : X * Y * X⁻¹ = Y^(Nat.card 𝓀[F])) :
    ∃ U : G →* H, IsLocallyConstant U ∧ (∀ g ∈ W, U g = 1) ∧ U φ = X ∧ U τ = Y := by
  let : TopologicalSpace H := ⊥
  let : DiscreteTopology H := ⟨rfl⟩
  obtain ⟨s,t,cs,hs,sφ,tτ,ht⟩ := markedToral_originalTameMarks433 φ τ hφ hτ gen
  obtain ⟨w,cw,wt⟩ := MarkedRoot.original_finite_reading n hn t ht
  let cyclic : ZMod n →+ Additive H := ZMod.lift n
    ⟨zmultiplesHom (Additive H) (Additive.ofMul Y),by
      change Additive.ofMul (Y ^ ((n : ℕ) : ℤ)) = Additive.ofMul (1 : H)
      rw [zpow_natCast,order]⟩
  let u : Multiplicative (ZMod n) →* H := AddMonoidHom.toMultiplicativeLeft cyclic
  let f := u.comp w
  have cf : Continuous f := (cw.comp u).continuous
  have ft : f t = Y := by
    rw [MonoidHom.comp_apply,wt]
    change (ZMod.lift n _ (1 : ZMod n) : Additive H).toMul = Y
    have one : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := by simp
    rw [one,ZMod.lift_coe]
    exact zpow_one Y
  obtain ⟨a,ca,ap⟩ := markedToral_unramifiedPowers433 X
  have hb := markedToral_unramifiedGenerator433.dense
  obtain ⟨V,cV,sV,tV⟩ := MarkedToralSplit.exists_split_hom_on_generators (deg) s hs
    markedToral_tameDegreeContinuous433 cs (Multiplicative.ofAdd 1) hb t ht f cf a ca (by
      rw [ap,ft,relation,← ft,← map_pow]
      apply congrArg f
      apply Subtype.ext
      change s (Multiplicative.ofAdd 1)*t.val*(s (Multiplicative.ofAdd 1))⁻¹=t.val^(Nat.card 𝓀[F])
      rw [sφ,tτ]
      exact markedToral_originalFrobeniusRelation433 φ hφ ⟨τ,hτ⟩)
  have lc : IsLocallyConstant (V.comp (q)) :=
    (IsLocallyConstant.iff_continuous _).mpr (cV.comp QuotientGroup.continuous_mk)
  refine ⟨V.comp (q),lc,?_,?_,?_⟩
  · intro g hg
    have h : (q) g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
    exact (congrArg V h).trans V.map_one
  · change V ((q) φ) = X
    rw [← sφ,sV,ap]
  · change V ((q) τ) = Y
    rw [← tτ,tV,ft]

#print axioms mainNumberFourTameUnique433
#print axioms mainNumberFourTameWild433
#print axioms mainNumberFourTameRealize433
end LiftingAudit.NumberField.SelmerOriginalPrime
end
