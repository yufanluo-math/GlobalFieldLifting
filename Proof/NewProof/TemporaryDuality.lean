module

public import NewProof.TemporaryCupClass
public import NewProof.TemporaryGlobalTrace

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The cohomological Poitou–Tate input and the cochain trace theorem

Only left nondegeneracy on cohomology is used. At exponent m the
target is written as ℤ/m, identified with the m-torsion of ℚ/ℤ by
1 ↦ 1/m. No field structure on the coefficients is required.
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Moving
variable {G P B Γ L M : Type} [Group G] [TopologicalSpace G] [Group Γ]
  {X : Sites G P B} {σ : G →* Γ} {m : ℕ} {χ : Γ →* (ZMod m)ˣ}
  [AddCommGroup M] [Module (ZMod m) M] {ρ : Γ →* (M ≃ₗ[ZMod m] M)}
  [Fintype L] [DecidableEq P] {t : L → B} [IsTopologicalGroup G]
  {inv : Invariants X m}
local notation "A" => ZMod m
local notation "Y" => tests X σ ρ χ (places X t)
local notation "Z" => cycles₂ X σ ρ t
local notation "U" => dualH1 X σ ρ χ (places X t)

/-- Left nondegeneracy of the trace of the cohomological cup product. -/
def Nondegenerate (H : TraceInputs X (χ.comp σ) inv t)
    (ρ : Γ →* (M ≃ₗ[A] M)) (lc : IsLocallyConstant σ)
    (hs : X.Supported (places X t) σ) : Prop :=
  ∀ z : compactH2 X σ ρ t, (∀ η : dualH1 X σ ρ χ (places X t),
    H.trace (compactCup (ρ:=ρ) (χ:=χ) lc hs z η) = 0) → z = 0

variable (H : TraceInputs X (χ.comp σ) inv t)
  (lc : IsLocallyConstant σ) (hs : X.Supported (places X t) σ)

def pairing (z : Z) : Module.Dual A Y :=
  (H.trace.comp (compactCup (ρ:=ρ) (χ:=χ) lc hs ((boundaries₂ X σ ρ t).mkQ z))).comp
    (dualBoundaries X σ ρ χ (places X t)).mkQ

include H lc hs in
theorem primitive (c : G → G → M) (b : Locals X t M) (z : Cone X σ ρ t c b) (η : Y) :
    ∃ α, Primitive X (places X t) σ ρ χ c η.val α := by
  obtain ⟨α,hα⟩ := (cup_cycle lc hs z η).fills H.injection
  exact ⟨α,hα.lc,hα.support,hα.eq⟩

theorem trace_formula (z : Z) (η : Y) {α : G → G → A}
    (hα : Primitive X (places X t) σ ρ χ z.val.1 η.val α) :
    pairing H lc hs z η =
      ∑ i, inv (t i) (restrict₂ X (t i) α + cup X σ ρ χ (t i) (z.val.2 i) η.val) :=
  H.trace_mk (a := α) (cupCycle lc hs z η) ⟨hα.lc,hα.support,hα.eq⟩

theorem exact_of_zero (pt : Nondegenerate H ρ lc hs) (z : Z)
    (h : ∀ η, pairing H lc hs z η = 0) :
    Exact X σ ρ t z.val.1 z.val.2 := by
  apply (zero_iff z).mp
  apply pt
  intro ξ
  obtain ⟨η,rfl⟩ := (dualBoundaries X σ ρ χ (places X t)).mkQ_surjective ξ
  exact h η

def realize [Finite M] [NeZero m] (hf : Finite U) (pt : Nondegenerate H ρ lc hs) :
    CompactTrace X σ ρ χ inv t where
  finite := dual_finite hf
  pair c b z := pairing H lc hs (ρ := ρ) ⟨(c,b),z⟩
  primitive c b z η := primitive H lc hs c b z η
  trace c b z η _ hα := trace_formula H lc hs (ρ := ρ) ⟨(c,b),z⟩ η hα
  injective c b z := exact_of_zero H lc hs pt ⟨(c,b),z⟩

#print axioms primitive
#print axioms trace_formula
#print axioms exact_of_zero
#print axioms realize
end NewProof.Temporary.PT
end
