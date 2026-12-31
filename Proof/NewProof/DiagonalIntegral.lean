module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.DiagonalModel
public import NewProof.DiagonalGenerators
public import NewProof.DiagonalLaurent
public import NewProof.DiagonalUniform
public import Mathlib.Topology.Algebra.Ring.Ideal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Uniform integral diagonal rigidity

The ambient group, equal characteristic DVR, Laurent series field,
test rows and finite levels are all specified in the statement.
The bounds are obtained before the level is chosen.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix PowerSeries LiftingAudit
open scoped PowerSeries.WithPiTopology

universe u
variable {k : Type u} [Field k] [Finite k] [TopologicalSpace k] [DiscreteTopology k]
    {n : Type*} [Fintype n] [DecidableEq n] (i₀ : n)

theorem integral_bounds :
    ∃ b c : ℕ, UniformCocycles X (model k i₀) b ∧
      UniformInvariants X (principalSL (n := n) (X : k⟦X⟧)) c := by
  classical
  let : Nonempty n := ⟨i₀⟩
  let : Infinite (k⟦X⟧) := series_infinite
  let : CompactSpace (k⟦X⟧) := compact_series
  let : CompactSpace (model k i₀) := compact_ambient _ _ _
  let : Finite (k⟦X⟧ ⧸ (Ideal.span {(X : k⟦X⟧)})^2) := finite_truncation 2
  obtain ⟨T, hT, hgen⟩ := finite_generators i₀ (principalUnit_val (k := k))
    series_maximal series_adic
  let := hT.fintype
  let g : T → model k i₀ := Subtype.val
  have hg : (Subgroup.closure (Set.range g)).topologicalClosure = ⊤ := by
    rw [show Set.range g = T from Subtype.range_coe]
    exact hgen
  have hH : principalSL X ≤ model k i₀ := ambient_le _ _ _
  have hm : HasDiagonals (model k i₀) X := ambient_diagonals principalUnit_val i₀
  have hE := continuous_laurent (k := k)
  obtain ⟨b, hb⟩ := integral_tested X X_irreducible (model k i₀) i₀ g hg hE
    (fun _ hcf hf ht => rational_equal (IsFractionRing.injective _ _) hE hH hm hcf hf ht)
  obtain ⟨c, hc⟩ := integral_fixed X X_irreducible (principalSL (n := n) (X : k⟦X⟧))
    (LaurentSeries k) i₀ le_rfl
  exact ⟨b,c,hb,hc⟩

theorem diagonal_integral :
    ∃ b c : ℕ, ∀ j : ℕ,
      (∀ f : model k i₀ → Matrix n n (Level k j),
        Continuous f → Crossed (levelRep j) f → Tests X f →
        ∃ B : Matrix n n (Level k j), ∀ g,
          Congr ((algebraMap k⟦X⟧ (Level k j) X)^b • f g) (boundary (levelRep j) B g)) ∧
      (∀ Y : Matrix n n (Level k j),
        (∀ g : principalSL (n := n) (X : k⟦X⟧), Congr (ad (levelRep j g) Y) Y) →
        Congr ((algebraMap k⟦X⟧ (Level k j) X)^c • Y) 0) := by
  obtain ⟨b, c, hb, hc⟩ := integral_bounds (k := k) i₀
  refine ⟨b, c, fun j => ?_⟩
  let : DiscreteTopology (Level k j) := level_discrete j
  exact ⟨hb (Level k j) (level_continuous j), hc (Level k j)⟩

#print axioms diagonal_integral
end NewProof.Diagonal
