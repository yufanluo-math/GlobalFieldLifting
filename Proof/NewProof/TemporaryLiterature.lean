module

public import NewProof.TemporaryTame

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The arithmetic input for auxiliary primes

These are statements about scalar invariants and compact duality for
arbitrary finite coefficient modules. They contain no lifting problem,
no matrix congruence subgroup and no selected auxiliary primes.
-/
noncomputable section
namespace NewProof.Temporary
open Moving Inertia
variable {G P B U : Type} [Group G] [TopologicalSpace G] [Group U]
    [DecidableEq P] {X : Sites G P B} {r : B} {p m : ℕ} {inv : Invariants X p}
    {u : X.decomp r → ZMod p} {Sa : Finset P}
    {η : G →* U} {ν : U →* (ZMod p)ˣ}

/-- Compact Poitou–Tate trace, including the primitive furnished by
degree-three localization. The listed places include all required ones. -/
def CompactDuality (X : Sites G P B) (Sa : Finset P) (χ₀ : G →* (ZMod p)ˣ)
    (inv : Invariants X p) : Prop :=
  ∀ (Γ M : Type) [Group Γ] [Finite Γ] [AddCommGroup M] [Module (ZMod p) M] [Finite M]
    (σ : G →* Γ) (χ : Γ →* (ZMod p)ˣ) (ρ : Γ →* (M ≃ₗ[ZMod p] M))
    (L : Type) [Fintype L] (t : L → B), IsLocallyConstant σ → χ.comp σ = χ₀ →
      X.Distinct t → Sa ⊆ places X t → X.Supported (places X t) σ →
      Nonempty (CompactTrace X σ ρ χ inv t)

/-- Each scalar invariant descends to local cohomology. -/
def BoundaryLaw (X : Sites G P B) (χ₀ : G →* (ZMod p)ˣ)
    (inv : Invariants X p) : Prop :=
  ∀ r, ∀ f : X.decomp r → ZMod p, IsLocallyConstant f →
    inv r (fun g h => (χ₀ g : ZMod p) * f h - f (g*h) + f g) = 0

/-- Scalar local field input, valid also at higher cyclotomic heights. -/
structure ScalarTheory (X : Sites G P B) (Sa : Finset P) (χ₀ : G →* (ZMod p)ˣ)
    (inv : Invariants X p) : Prop where
  boundary : BoundaryLaw X χ₀ inv
  scalar : ∀ r, X.prime r ∉ Sa → ∃ u, ScalarFacts X r χ₀ inv u
  unram : ∀ r, X.prime r ∉ Sa → X.Split χ₀.ker r → UnramifiedInvariant X r inv

/-- The small cyclotomic character is the mod-p reduction of η. -/
structure Literature (X : Sites G P B) (Sa : Finset P) (η : G →* U)
    (ν : U →* (ZMod p)ˣ) (inv : Invariants X p) : Prop where
  localField : ScalarTheory X Sa (ν.comp η) inv
  globalField : CompactDuality X Sa (ν.comp η) inv

variable {χ₀ : G →* (ZMod p)ˣ}

omit [DecidableEq P] in
theorem scalar_at_split (ar : ScalarFacts X r χ₀ inv u) (sp : X.Split χ₀.ker r) :
    ScalarFacts X r (1 : G →* (ZMod p)ˣ) inv u := by
  have e : χ₀.comp (X.decomp r).subtype =
      (1 : G →* (ZMod p)ˣ).comp (X.decomp r).subtype :=
    DFunLike.ext _ _ fun x => sp x.property
  refine ⟨ar.free,ar.frob,ar.unram,?_⟩
  rw [← e]
  exact ar.kum

omit [DecidableEq P] in
theorem boundary_at_split (hd : BoundaryLaw X χ₀ inv) (sp : X.Split χ₀.ker r) :
    SplitCup.Boundaries X r p (inv r) := by
  intro f hf
  have e (g : X.decomp r) : (χ₀ g).val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp (sp g.property))
  simpa only [e,one_mul] using hd r f hf

omit [DecidableEq P] in
theorem ScalarTheory.split [NeZero p] (ar : ScalarTheory X Sa χ₀ inv)
    (hr : X.prime r ∉ Sa) (sp : X.Split χ₀.ker r)
    {q l : ℕ} (T : Mixed.PrimeData X r l q)
    (hm : ∃ k : ℕ, p = l^k) (hq : (q : ZMod p) = 1)
    (hq₄ : p = l → l = 2 → (q : ZMod 4) = 1) :
    Nonempty (SplitCup.Facts X r l p (inv r)) := by
  obtain ⟨u,hu⟩ := ar.scalar r hr
  exact split_cup_facts T hm hq hq₄ (scalar_at_split hu sp) (boundary_at_split ar.boundary sp)

#print axioms ScalarTheory.split
end NewProof.Temporary
end
