module

public import GroundTheory.ProfiniteCohomology.GaloisModules.Discrete
public import GroundTheory.ProfiniteCohomology.DiscreteModules.IsDiscreteRepIffForallExistsOpenNormalSubgroup

@[expose] public section


/-! The actual Kummer ratio of a chosen nonzero radical as a locally
constant scalar character when the roots of unity are fixed. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.ProfCoh

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 700000

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  (n : ℕ) (π : K) (γ : Ω) (hγ0 : γ ≠ 0) (hγ : γ ^ n = algebraMap K Ω π)

include hγ0 hγ in
private theorem radicalRatio_pow_eq_one (g : Gal(Ω/K)) : (g γ / γ) ^ n = 1 := by
  have hnonzero : algebraMap K Ω π ≠ 0 := hγ ▸ pow_ne_zero n hγ0
  rw [div_pow, ← map_pow, hγ, g.commutes, div_self hnonzero]

/-- The ratio between the conjugate of a radical and the chosen radical. -/
def localKummerRatio (g : Gal(Ω/K)) : rootsOfUnity n Ω :=
  ⟨Units.mk0 (g γ / γ) (div_ne_zero ((map_ne_zero g).mpr hγ0) hγ0),
    (mem_rootsOfUnity n _).mpr (Units.ext (radicalRatio_pow_eq_one n π γ hγ0 hγ g))⟩

theorem localKummerRatio_val (g : Gal(Ω/K)) :
    (((localKummerRatio n π γ hγ0 hγ g : rootsOfUnity n Ω) : Ωˣ) : Ω) = g γ / γ :=
  rfl

theorem localKummerRatio_locallyConstant [IsGalois K Ω] :
    IsLocallyConstant (localKummerRatio n π γ hγ0 hγ) := by
  have hlc : IsLocallyConstant (fun g : Gal(Ω/K) => g γ) :=
    isLocallyConstant_apply (galAddInt.{0} K Ω) γ
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => (hlc.eventually_eq g).mono ?_
  intro h hh
  apply Subtype.ext
  apply Units.ext
  change h γ / γ = g γ / γ
  rw [hh]

variable (hfixed : ∀ (g : Gal(Ω/K)) (x : Ω), x ^ n = 1 → g x = x)

/-- Local constancy is separate from the group-homomorphism property.
Fixed roots make the actual Kummer ratio multiplicative. -/
def localKummerRatioHom : Gal(Ω/K) →* rootsOfUnity n Ω where
  toFun := localKummerRatio n π γ hγ0 hγ
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    change γ / γ = 1
    exact div_self hγ0
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    change g (h γ) / γ = (g γ / γ) * (h γ / γ)
    have hh : h γ = (h γ / γ) * γ := (div_mul_cancel₀ _ hγ0).symm
    calc
      g (h γ) / γ = g ((h γ / γ) * γ) / γ := congrArg (fun z => g z / γ) hh
      _ = (g γ / γ) * (h γ / γ) := by
        rw [map_mul, hfixed g (h γ / γ) (radicalRatio_pow_eq_one n π γ hγ0 hγ h)]
        simp only [div_eq_mul_inv, mul_left_comm, mul_comm]

#print axioms localKummerRatio_val
#print axioms localKummerRatio_locallyConstant
#print axioms localKummerRatioHom

end LiftingAudit
