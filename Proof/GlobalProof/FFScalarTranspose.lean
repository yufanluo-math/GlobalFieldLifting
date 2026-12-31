module

public import GlobalProof.FFScalarCup

@[expose] public section


/-!
# The transpose over arbitrary finite modules of exponent dividing p^j

Use the trace on genuine scalar cohomology, descend the primitive from
the absolute group and evaluate the ordinary compact pairing. No step
requires that the module is free or that the action is semisimple.
-/
noncomputable section
namespace GlobalProof.FF.Scalar
open NewProof NewProof.Selmer NewProof.Selmer.Unified
open NewProof.Temporary.PT NewProof.Temporary.PT.ByInertia NewProof.Inertia
open NewProof.Moving.Number GroundTheory.ProfCoh
set_option maxRecDepth 10500
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 130000

variable {G P B Γ V Q M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Γ] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Fintype V] [DecidableEq P] {X : Sites G P B} {t : V → B} {π : G →* Q}
    {p j : ℕ} [Fact p.Prime] [AddCommGroup M] [Module (ZMod (p^j)) M] [Finite M]
    [TopologicalSpace M] [DiscreteTopology M] {σ : Q →* Γ}
    (ρ : Γ →* (M ≃ₗ[ZMod (p^j)] M)) (χ : Γ →* (ZMod (p^j))ˣ)
    (H : ByInertia X (Inertia.places X t) π) (lc : IsLocallyConstant σ)
    (θ : Q →* ℤ_[p]ˣ) (eq : ∀ g, (χ (σ g)).val = PadicInt.toZModPow j (θ g).val)
    (inv : ∀ i, (branch X t i → branch X t i → RationalCircle) → RationalCircle)
local notation "A" => ZMod (p^j)
local notation "Z" => ordinaryZ H ρ lc
local notation "D₀" => cartier σ ρ χ lc
local notation "T₀" => primal ρ lc
local notation "ω" => χ.comp (σ.comp π)
local notation "ℒ" => placeMap X t π
local notation "E₀" => twistedDual ρ χ lc θ eq
local instance : IsTopologicalAddGroup M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul (ZMod (p^j)) M := ⟨fun _ => continuous_of_discreteTopology⟩

theorem transpose_of_cup (J : ScalarInvariants X ω)
    (coord : ∀ i (a : scalarCycles ((ω).comp (X.decomp (t i)).subtype)),
      embed (p^j) (J (t i) ((scalarBoundaries _).mkQ a)) =
      inv i (fun g h => embed (p^j) (a.val g h)))
    (W : CupPair ℒ H.place_continuous inv T₀ D₀ (continuousAction ρ lc) E₀)
    (T : TraceInputs X ω (extended J) t) :
    Function.Surjective (H.transpose (ρ := ρ) lc T) := by
  apply character_surjective (F := ordinaryH H ρ lc) (diff H ρ lc).range.mkQ
    (diff H ρ lc).range.mkQ_surjective D₀ W.pair W.perfect
  intro z y
  let c := tracedCup H lc z y
  obtain ⟨a,ha⟩ := (show Cone₃ X ω t c.val.1 c.val.2 from c.property).fills T.injection
  obtain ⟨b,hb,d,db⟩ := descend_fill H lc z y ha
  have hf (g h k : Q) : cycloRep j (θ g) • embed (p^j) (b h k) -
      embed (p^j) (b (g*h) k) + embed (p^j) (b g (h*k)) - embed (p^j) (b g h) =
      (E₀).e.pair ((H.normalization lc z).val.1 (g,h)) ((D₀).act (g*h) (y.val k)) := by
    change _ = embed (p^j) (transform ρ χ (σ (g*h)) (y.val k) ((H.normalization lc z).val.1 (g,h)))
    rw [← embed_twist,← eq,← map_sub,← map_add,← map_sub,db]
  have hw := W.trace (H.normalization lc z) y (fun g h => embed (p^j) (b g h))
    (hb.comp (embed (p^j))) (fun _ _ => embed_zero _) hf
  rw [traced_formula H lc J T z y ha]
  refine Eq.trans ?_ (hw.symm.trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    rw [coord i]
    apply congrArg (inv i)
    funext g h
    rw [local_digit H lc z y ha d,map_add]
    rfl
  · exact congrArg (fun x => W.pair x ((D₀).cl y)) (H.normalization_cl lc z)

#print axioms transpose_of_cup
end GlobalProof.FF.Scalar
end
