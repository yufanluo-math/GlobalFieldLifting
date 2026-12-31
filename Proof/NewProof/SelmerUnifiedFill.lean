module

public import NewProof.SelmerUnifiedTrace

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Descent of the global primitive in a compact scalar cup

The primitive is supported in S in each variable. Its differential
after descent is the cup of the normalized ordinary cocycle and the
ordinary dual one-cocycle on the unramified-outside-S quotient.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NewProof.Temporary.PT NewProof.Temporary.PT.ByInertia NewProof.Inertia
open NewProof.Moving.Number GroundTheory.ProfCoh
set_option maxRecDepth 7800
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 72000
variable {G P B Γ I Q M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group Γ] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [Fintype I] [DecidableEq P] {X : Sites G P B} {t : I → B} {π : G →* Q}
    {m : ℕ} [AddCommGroup M] [Module (ZMod m) M] [TopologicalSpace M] [DiscreteTopology M]
    {σ : Q →* Γ} {ρ : Γ →* (M ≃ₗ[ZMod m] M)} {χ : Γ →* (ZMod m)ˣ}
    (H : ByInertia X (places X t) π) (lc : IsLocallyConstant σ)
local notation "A" => ZMod m
local notation "Z" => ordinaryZ H ρ lc
local notation "D" => cartier σ ρ χ lc
local notation "ω" => χ.comp (σ.comp π)
local instance : IsTopologicalAddGroup M :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul (ZMod m) M := ⟨fun _ => continuous_of_discreteTopology⟩

theorem descend_fill (z : Z) (y : (D).cycles) {a : G → G → A}
    (ha : Fills X (places X t) ω (tracedCup H lc z y).val.1 a) :
    ∃ b : Q → Q → A, IsLocallyConstant (Function.uncurry b) ∧
      (∀ x y, a x y = b (π x) (π y)) ∧
      ∀ g h k, (χ (σ g)).val * b h k - b (g*h) k + b g (h*k) - b g h =
        transform ρ χ (σ (g*h)) (y.val k) ((H.normalization lc z).val.1 (g,h)) := by
  obtain ⟨b,hb,e⟩ := H.supported₂.mp ⟨ha.lc,ha.support⟩
  refine ⟨b,hb,e,?_⟩
  intro g h k
  obtain ⟨g,rfl⟩ := H.quotient.surjective g
  obtain ⟨h,rfl⟩ := H.quotient.surjective h
  obtain ⟨k,rfl⟩ := H.quotient.surjective k
  have d := ha.eq g h k
  change (χ (σ (π g))).val * a h k - a (g*h) k + a g (h*k) - a g h =
    transform ρ χ (σ (π (g*h))) (y.val (π k)) ((H.normalization lc z).val.1 (π g,π h)) at d
  rw [e,e,e,e,map_mul π,map_mul π] at d
  exact d

theorem local_digit (z : Z) (y : (D).cycles) {a : G → G → A}
    (ha : Fills X (places X t) ω (tracedCup H lc z y).val.1 a)
    {b : Q → Q → A} (e : ∀ x y, a x y = b (π x) (π y)) (i : I)
    (g h : branch X t i) :
    (traceLocal H lc z y a ha i).val g h = b (π g) (π h) +
      transform ρ χ (σ (π g)) (y.val (π h)) ((H.normalization lc z).val.2 i g) :=
  congrArg (fun x => x + _) (e g h)

#print axioms descend_fill
#print axioms local_digit
end NewProof.Selmer.Unified
