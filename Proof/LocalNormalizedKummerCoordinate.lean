module

public import LocalKummerRatioCoordinate
public import LocalInertiaUniformizerRoot
public import LocalNormRootsFixed

@[expose] public section


/-! Normalize the Kummer scalar coordinate on an actual inertia element
and a chosen lift of arithmetic Frobenius. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.LocalField ValuativeRel

set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1000000

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω]
  [IsValuativeTopology Ω] [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]

private def scalarOfKummerRatio (n : ℕ+) (π : 𝒪[K]) (γ : Ω) (hγ0 : γ ≠ 0)
    (hγ : γ ^ (n : ℕ) = algebraMap K Ω (π : K))
    (hnorm : (n : ℕ) ∣ Nat.card 𝓀[K] - 1)
    (e : Additive (rootsOfUnity (n : ℕ) Ω) ≃+ ZMod n) :
    Gal(Ω/K) →* Multiplicative (ZMod n) :=
  let κ := localKummerRatioHom (n : ℕ) (π : K) γ hγ0 hγ
    (fun g z hz => localNorm_roots_fixed (K := K) hnorm g z hz)
  { toFun := fun g => Multiplicative.ofAdd (e (Additive.ofMul (κ g)))
    map_one' := by
      change e (Additive.ofMul (κ 1)) = 0
      rw [map_one]
      exact e.map_zero
    map_mul' := fun g h => by
      change e (Additive.ofMul (κ (g * h))) =
        e (Additive.ofMul (κ g)) + e (Additive.ofMul (κ h))
      rw [map_mul]
      exact e.map_add _ _ }

/-- With the roots identified with the scalar ring, there are actual
Frobenius and inertia representatives with Kummer values zero and one. -/
theorem exists_normalized_local_kummer_coordinate (n : ℕ+) (π : 𝒪[K])
    (hπ : Irreducible π) (γ : Ω) (hγ0 : γ ≠ 0) (hγ : γ ^ (n : ℕ) = algebraMap K Ω (π : K))
    (hnorm : (n : ℕ) ∣ Nat.card 𝓀[K] - 1)
    (e : Additive (rootsOfUnity (n : ℕ) Ω) ≃+ ZMod n) :
    ∃ φ τ : Gal(Ω/K), unramifiedDegree K Ω φ = Multiplicative.ofAdd 1 ∧
      τ ∈ inertiaGroup K Ω ∧
      ∃ r : Gal(Ω/K) → ZMod n, IsLocallyConstant r ∧
        (∀ g h, r (g * h) = r g + r h) ∧ r φ = 0 ∧ r τ = 1 := by
  let ζ : rootsOfUnity (n : ℕ) Ω := Additive.toMul (e.symm 1)
  let χ := scalarOfKummerRatio n π γ hγ0 hγ hnorm e
  let r (g : Gal(Ω/K)) : ZMod n := Multiplicative.toAdd (χ g)
  have hrLC : IsLocallyConstant r :=
    (localKummerRatio_locallyConstant (n : ℕ) (π : K) γ hγ0 hγ).comp
      (fun z => e (Additive.ofMul z))
  have hrHom (g h : Gal(Ω/K)) : r (g * h) = r g + r h :=
    congrArg Multiplicative.toAdd (map_mul χ g h)
  have hζpow : ((ζ : Ωˣ) : Ω) ^ (n : ℕ) = 1 :=
    congrArg (fun x : Ωˣ => (x : Ω)) ((mem_rootsOfUnity (n : ℕ) _).mp ζ.2)
  obtain ⟨τ, hτI, hτγ⟩ :=
    localInertia_moves_uniformizer_root (n : ℕ) n.2 π hπ γ ((ζ : Ωˣ) : Ω) hγ hζpow
  have hτratio : localKummerRatio (n : ℕ) (π : K) γ hγ0 hγ τ = ζ := by
    apply Subtype.ext
    apply Units.ext
    change τ γ / γ = ((ζ : Ωˣ) : Ω)
    rw [hτγ, mul_div_cancel_right₀ _ hγ0]
  have hτr : r τ = 1 := by
    change e (Additive.ofMul (localKummerRatio (n : ℕ) (π : K) γ hγ0 hγ τ)) = 1
    rw [hτratio]
    exact e.apply_symm_apply 1
  have hτdeg : unramifiedDegree K Ω τ = 1 := by
    rwa [inertiaGroup, ← ker_unramifiedDegree] at hτI
  obtain ⟨σ, hσ⟩ := (unramifiedDegree_surjective (K := K) (Ω := Ω))
    (Multiplicative.ofAdd 1)
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (r σ)
  let φ := τ ^ (-m) * σ
  have hφdeg : unramifiedDegree K Ω φ = Multiplicative.ofAdd 1 := by
    change unramifiedDegree K Ω (τ ^ (-m) * σ) = _
    rw [map_mul, map_zpow, hτdeg, one_zpow, one_mul, hσ]
  have hτχ : χ τ = Multiplicative.ofAdd (1 : ZMod n) := hτr
  have hφr : r φ = 0 := by
    change Multiplicative.toAdd (χ (τ ^ (-m) * σ)) = 0
    rw [map_mul, map_zpow, hτχ]
    change (-m) • (1 : ZMod n) + r σ = 0
    rw [neg_smul, zsmul_one, hm, neg_add_cancel]
  exact ⟨φ, τ, hφdeg, hτI, r, hrLC, hrHom, hφr, hτr⟩

#print axioms exists_normalized_local_kummer_coordinate

end LiftingAudit
