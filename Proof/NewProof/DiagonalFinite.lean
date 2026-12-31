module

public import NewProof.DiagonalLocal
public import NewProof.DiagonalTranspose

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Finite diagonal detection on the actual additive dual

Only integer bounds from the integral theorem and the normalized inertia
tests are needed here. The auxiliary group can retain arbitrarily much
more information than is visible in the matrix quotient.
-/
noncomputable section
namespace NewProof.Diagonal
open Graded Matrix PowerSeries IsLocalRing
open scoped PowerSeries.WithPiTopology

variable {n J R Δ k : Type*} [Fintype n] [DecidableEq n] [Group J]
    [CommRing R] [IsLocalRing R] [CommGroup Δ] [Field k] [Finite k]
    [TopologicalSpace k] [DiscreteTopology k] {p : ℕ} [Fact p.Prime]
    [CharP k p] [Algebra (ZMod p) k]
    {P : J →* GL n R} {δ : J →* Δ} {π : R} {u : Rˣ} {z : Δ}
    {χ : J →* (ZMod p)ˣ}

/-- Proposition 7.4 with local cup products evaluated at inertia. -/
theorem diagonal_finite (i₀ : n) {b c w : ℕ} (hb : LevelBounds k i₀ b c w)
    (hw : 0 < w) (hbc : b+c ≤ w-1)
    (h : JointImage P δ π) (hu : u.val = 1+π) (hπ : π ∈ maximalIdeal R)
    (hn : IsNilpotent (Ideal.span {π})) {r : ℕ} (hz : z^(p^r) = 1)
    (hχ : ∀ g, δ g ∈ Subgroup.zpowers z → χ g = 1)
    (q : R →+* Level k (w+1)) (hq : Function.Surjective q)
    (hk : RingHom.ker q = (Ideal.span {π})^(w+1)) (he : level k (w+1) X = q π)
    {η : J → Dual n (Level k w) p}
    (hη : DualCrossed ((GeneralLinearGroup.map ((lower k w).comp q)).comp P) χ η)
    (htest : ∀ i, AtPrime P δ π u z ((lower k w).comp q) η i) :
    DualKilled ((GeneralLinearGroup.map ((lower k w).comp q)).comp P) χ η
      ((level k w X)^(w-1)) := by
  let H := marked P δ π z
  have hχ' (g : J) (hg : g ∈ H) : liftTwist (Level k w) χ g = 1 := by
    unfold liftTwist
    rw [MonoidHom.comp_apply,hχ _ hg.2,map_one]
  obtain ⟨f,hef,hf⟩ := hη.represent i₀ hw
  have hrest := hf.restrict hχ'
  have hy := fun i => h.standard_test hu hrest i ((htest i).diagonal hef)
  have hM := h.restrict hu (z := z) (fun i => by
    obtain ⟨y,hy₁,hy₂,_⟩ := hy i
    exact ⟨y,hy₁,hy₂⟩)
  obtain ⟨⟨A,hA⟩,hfix⟩ := hM.restrict_bounds i₀ hπ hn hz hb q hq hk he
    (f := fun y : H => f y.val) hrest hy
  apply transport_boundary hw hef
  exact hf.effect hχ' (level k w X) hbc
    ⟨A,fun g hg => hA ⟨g,hg⟩⟩ (fun Y hY => hfix Y fun g => hY _ g.prop)

#print axioms diagonal_finite
end NewProof.Diagonal
