module

public import NewProof.BlocksBilinear

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A single nonempty set of blocks works simultaneously for every
class inflated from the variable finite image. The number of equations
is bounded using functions on the fixed ambient finite product. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => (M →ₗ[A] A)

variable [DecidableEq P] {t : L → B} {q : I → B} {c : G → G → M}
  {b : Locals X t M} {n : Locals X q M} {inv : Invariants X p}
local notation "Old" => (tests X σ ρ χ (places X t))


variable {e : G → G → M} {b' : Locals X t M}

open NewProof.Blocks
omit [TopologicalSpace G] [DecidableEq P] in
theorem extend_from_range (D : G →* J) (η : G → Vd) (h : Inflated D.rangeRestrict η) :
    Inflated D η := by
  classical
  obtain ⟨f,hf⟩ := h
  refine ⟨fun j => if hj : j ∈ D.range then f ⟨j,hj⟩ else 0,?_⟩
  intro g
  simp only [hf,dif_pos (show D g ∈ D.range from ⟨g,rfl⟩)]
  rfl

omit [TopologicalSpace G] [DecidableEq P] [Fintype L] in
theorem cochains_degree [Finite M] {d : ℕ} {w : Finset I → Ambient X t M}
    (gl : ∀ x y, Low d (fun a => (w a).1 x y))
    (lo : ∀ j x, Low d (fun a => (w a).2 j x)) : Low d w := by
  let f (a : Finset I) (z : G × G) := (w a).1 z.1 z.2
  let g (a : Finset I) (z : Σ j, X.decomp (t j)) := (w a).2 z.1 z.2
  have hf := Low.pi f (fun z => gl z.1 z.2)
  have hg := Low.pi g (fun z => lo z.1 z.2)
  have hf' : Low d (fun a => (w a).1) :=
    hf.map (fun v x y => v (x,y)) (fun _ _ => rfl)
  have hg' : Low d (fun a => (w a).2) :=
    hg.map (fun v j x => v ⟨j,x⟩) (fun _ _ => rfl)
  exact hf'.pair hg'

def equationCount (J M : Type) [AddCommGroup M] (p : ℕ) [Module (ZMod p) M] :=
  Nat.card (J → (M →ₗ[ZMod p] ZMod p))

theorem choose_blocks [Finite M] [Finite J] [Fact p.Prime] (T : CompactTrace X σ ρ χ inv t) (d₁ d₂ : ℕ)
    (w : Finset I → Ambient X t M) (j : Finset I → G →* J)
    (z : ∀ a, Cone X σ ρ t (w a).1 (w a).2) (zero : w ∅ = 0)
    (gl : ∀ x y, Low d₁ (fun a => (w a).1 x y))
    (lo : ∀ i x, Low d₁ (fun a => (w a).2 i x))
    (jr : ∀ g, Read p d₂ (fun a => j a g))
    (size : (d₁+d₂)*(p-1)*equationCount J M p < Fintype.card I) :
    ∃ a : Finset I, a.Nonempty ∧
      ∀ η, Inflated (j a).rangeRestrict η.val → T.pair _ _ (z a) η = 0 := by
  classical
  let := Fintype.ofFinite M
  let := Fintype.ofFinite J
  let : Finite (M →ₗ[A] A) := Finite.of_injective (fun f : M →ₗ[A] A => (f : M → A))
    (fun _ _ e => LinearMap.ext (congrFun e))
  let := Fintype.ofFinite (M →ₗ[A] A)
  obtain ⟨B₀⟩ := T.extend
  let F (u : J → Vd) (a : Finset I) := B₀.form (w a) (u ∘ j a)
  have hw := cochains_degree gl lo
  have low (u : J → Vd) : Low (d₁+d₂) (F u) := by
    have aux : Low d₂ (fun a => u ∘ j a) :=
      Low.pi _ (fun g => (jr g).low u)
    exact hw.bi aux B₀.form B₀.left B₀.right
  have h0 (u) : F u ∅ = 0 := by unfold F; rw [zero,B₀.zero_left]
  obtain ⟨a,ha,h⟩ := nonzero_block F low h0 (by
    simpa only [equationCount,Nat.card_eq_fintype_card] using size)
  refine ⟨a,ha,?_⟩
  intro η hη
  obtain ⟨u,hu⟩ := extend_from_range (j a) η.val hη
  rw [← B₀.agrees _ _ (z a),show η.val = u ∘ j a from funext hu]
  exact h u

#print axioms choose_blocks
end NewProof.Inertia
end
