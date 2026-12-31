module

public import SeedScalarCharacterCocycle
public import LocalNormalizedKummerCoordinate

@[expose] public section


/-! Preserve the actual Kummer action when choosing the marks that
make the uniformizer character vanish at arithmetic Frobenius. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1600000
set_option quotPrecheck false
set_option hygiene false

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]

variable (n : ℕ+) (e : Additive (rootsOfUnity (n : ℕ) Ω) ≃+ ZMod n)

def seedMarkedRoot : Ωˣ :=
  ((Additive.toMul (e.symm 1) : rootsOfUnity (n : ℕ) Ω) : Ωˣ)

omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] in
theorem seedMarkedRoot_pow : seedMarkedRoot n e ^ (n : ℕ) = 1 :=
  (mem_rootsOfUnity _ _).mp (Additive.toMul (e.symm 1)).property

omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [ValuativeExtension K Ω] [IsSepClosure K Ω] in
theorem seedMarkedRoot_fixed (hnorm : (n : ℕ) ∣ Nat.card 𝓀[K] - 1)
    (g : Gal(Ω / K)) : g ((seedMarkedRoot n e : Ωˣ) : Ω) = (seedMarkedRoot n e : Ωˣ) := by
  apply localNorm_roots_fixed (K := K) hnorm g _
  rw [← Units.val_pow_eq_pow_val, seedMarkedRoot_pow, Units.val_one]

variable (a : 𝒪[K]) (γ : Ωˣ) (hγ : (γ : Ω) ^ (n : ℕ) = algebraMap K Ω (a : K))
  (hnorm : (n : ℕ) ∣ Nat.card 𝓀[K] - 1)

local notation "G" => Gal(Ω / K)
local notation "ratio" => localKummerRatio (n : ℕ) (a : K) (γ : Ω) γ.ne_zero hγ

private def seedKummerCharacterMul : G →* Multiplicative (ZMod n) where
  toFun g := Multiplicative.ofAdd (e (Additive.ofMul ((ratio) g)))
  map_one' := by
    have h := (localKummerRatioHom (n : ℕ) (a : K) (γ : Ω) γ.ne_zero hγ
      (fun g z hz => localNorm_roots_fixed (K := K) hnorm g z hz)).map_one
    change (ratio) 1 = 1 at h
    change e (Additive.ofMul ((ratio) 1)) = 0
    rw [h]
    exact e.map_zero
  map_mul' g h := by
    have hh := (localKummerRatioHom (n : ℕ) (a : K) (γ : Ω) γ.ne_zero hγ
      (fun g z hz => localNorm_roots_fixed (K := K) hnorm g z hz)).map_mul g h
    change (ratio) (g * h) = (ratio) g * (ratio) h at hh
    change e (Additive.ofMul ((ratio) (g * h))) =
      e (Additive.ofMul ((ratio) g)) + e (Additive.ofMul ((ratio) h))
    rw [hh]
    exact e.map_add _ _

def seedKummerCharacter (g : G) : ZMod n :=
  (seedKummerCharacterMul n e a γ hγ hnorm g).toAdd

omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω] in
theorem seedKummerCharacter_locallyConstant :
    IsLocallyConstant (seedKummerCharacter n e a γ hγ hnorm) :=
  (localKummerRatio_locallyConstant (n : ℕ) (a : K) (γ : Ω) γ.ne_zero hγ).comp
    (fun z => e (Additive.ofMul z))

omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [ValuativeExtension K Ω] [IsSepClosure K Ω] in
theorem seedKummerCharacter_mul (g h : G) :
    seedKummerCharacter n e a γ hγ hnorm (g * h) =
      seedKummerCharacter n e a γ hγ hnorm g + seedKummerCharacter n e a γ hγ hnorm h :=
  congrArg Multiplicative.toAdd ((seedKummerCharacterMul n e a γ hγ hnorm).map_mul g h)

omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [ValuativeExtension K Ω] [IsSepClosure K Ω] in
theorem seedKummerCharacter_action (g : G) :
    g (γ : Ω) = ((seedMarkedRoot n e : Ωˣ) : Ω) ^ (seedKummerCharacter n e a γ hγ hnorm g).val * γ := by
  let k := seedKummerCharacter n e a γ hγ hnorm g
  have hsmul : e.symm k = k.val • e.symm 1 := by
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hratio : e.symm k = Additive.ofMul ((ratio) g) := e.symm_apply_apply _
  have hv := congrArg (fun x : Additive (rootsOfUnity (n : ℕ) Ω) =>
    (((Additive.toMul x : rootsOfUnity (n : ℕ) Ω) : Ωˣ) : Ω)) (hratio.symm.trans hsmul)
  change (((ratio) g : Ωˣ) : Ω) = _ at hv
  rw [toMul_nsmul] at hv
  change g (γ : Ω) / γ = ((seedMarkedRoot n e : Ωˣ) : Ω) ^ k.val at hv
  exact (div_eq_iff γ.ne_zero).mp hv

theorem exists_seedKummerCharacter_marks (ha : Irreducible a) :
    ∃ φ τ : G, unramifiedDegree K Ω φ = Multiplicative.ofAdd 1 ∧ τ ∈ inertiaGroup K Ω ∧
      seedKummerCharacter n e a γ hγ hnorm φ = 0 ∧ seedKummerCharacter n e a γ hγ hnorm τ = 1 := by
  have hz : ((seedMarkedRoot n e : Ωˣ) : Ω) ^ (n : ℕ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, seedMarkedRoot_pow, Units.val_one]
  obtain ⟨τ, hτ, hτγ⟩ := localInertia_moves_uniformizer_root (n : ℕ) n.property a ha (γ : Ω)
    ((seedMarkedRoot n e : Ωˣ) : Ω) hγ hz
  have hτr : (ratio) τ = Additive.toMul (e.symm 1) := by
    apply Subtype.ext
    apply Units.ext
    change τ (γ : Ω) / γ = (seedMarkedRoot n e : Ωˣ)
    rw [hτγ, mul_div_cancel_right₀ _ γ.ne_zero]
  have hτval : seedKummerCharacter n e a γ hγ hnorm τ = 1 := by
    change e (Additive.ofMul ((ratio) τ)) = 1
    rw [hτr]
    exact e.apply_symm_apply 1
  have hτdeg : unramifiedDegree K Ω τ = 1 := by
    rwa [inertiaGroup, ← ker_unramifiedDegree] at hτ
  obtain ⟨σ, hσ⟩ := (unramifiedDegree_surjective (K := K) (Ω := Ω))
    (Multiplicative.ofAdd 1)
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (seedKummerCharacter n e a γ hγ hnorm σ)
  let φ := τ ^ (-m) * σ
  refine ⟨φ, τ, ?_, hτ, ?_, hτval⟩
  · change unramifiedDegree K Ω (τ ^ (-m) * σ) = _
    rw [map_mul, map_zpow, hτdeg, one_zpow, one_mul, hσ]
  · let χ := seedKummerCharacterMul n e a γ hγ hnorm
    have hτχ : χ τ = Multiplicative.ofAdd (1 : ZMod n) := hτval
    change Multiplicative.toAdd (χ (τ ^ (-m) * σ)) = 0
    rw [map_mul, map_zpow, hτχ]
    change (-m) • (1 : ZMod n) + seedKummerCharacter n e a γ hγ hnorm σ = 0
    rw [neg_smul, zsmul_one, hm, neg_add_cancel]

def seedKummerScalarCocycle : cocycles (zmodRep.{0} G n) 1 :=
  seedScalarCocycleOfCharacter (seedKummerCharacter n e a γ hγ hnorm)
    (seedKummerCharacter_locallyConstant n e a γ hγ hnorm) (seedKummerCharacter_mul n e a γ hγ hnorm)

omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω] in
theorem seedKummerScalarCocycle_value (g : G) :
    zmodCocycleHom (seedKummerScalarCocycle n e a γ hγ hnorm) g =
      seedKummerCharacter n e a γ hγ hnorm g :=
  seedScalarCocycleOfCharacter_value _ _ _ g

#print axioms seedMarkedRoot_fixed
#print axioms seedKummerCharacter_action
#print axioms exists_seedKummerCharacter_marks
#print axioms seedKummerScalarCocycle_value

end LiftingAudit
