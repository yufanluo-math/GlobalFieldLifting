module

public import NewProof.InertiaCone
public import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Extension of the support by split primes. The old primitive is
retained, and the new local two-cocycle is shown to be unramified
before applying the vanishing of H² of the unramified quotient. -/
noncomputable section
namespace NewProof.Inertia
open Finset NewProof.Moving

variable {G P B Γ J E I L M : Type} [Group G] [TopologicalSpace G] [Group Γ] [Group J] [Group E]
  {X : Sites G P B} {σ : G →* Γ} {p : ℕ} {χ : Γ →* (ZMod p)ˣ}
  [AddCommGroup M] [Module (ZMod p) M] {ρ : Γ →* (M ≃ₗ[ZMod p] M)}
  {D : G →* J} {S : Finset P} [Fintype I] [Fintype L]
local notation "A" => ZMod p
local notation "Vd" => M →ₗ[A] A

local notation "Y" => (tests X σ ρ χ S)

variable {r : B} {inv : Invariants X p} {c : G → G → M} {α : G → G → ZMod p}
  {b : X.decomp r → M}

def UnramLocal {T : Type} (X : Sites G P B) (r : B) (b : X.decomp r → T) : Prop :=
  ∀ a : X.decomp r, (a : G) ∈ X.inertia r → ∀ x, b (x*a) = b x

def UnramLocal₂ {T : Type} (X : Sites G P B) (r : B)
    (w : X.decomp r → X.decomp r → T) : Prop :=
  ∀ a : X.decomp r, (a : G) ∈ X.inertia r → ∀ x y,
    w (x*a) y = w x y ∧ w x (y*a) = w x y

def UnramifiedInvariant (X : Sites G P B) (r : B) (inv : Invariants X p) : Prop :=
  ∀ w : X.decomp r → X.decomp r → A, IsLocallyConstant (Function.uncurry w) →
    UnramLocal₂ X r w →
    (∀ x y z, w y z - w (x*y) z + w x (y*z) - w x y = 0) → inv r w = 0

omit [TopologicalSpace G] in
theorem split_cup (sp : X.Split σ.ker r) (η : G → Vd) :
    cup X σ ρ χ r b η = fun x y : X.decomp r => η y (b x) := by
  funext x y
  simp [cup,ev,show σ x = 1 from sp x.property]

theorem local_add (sp : X.Split σ.ker r) (η : Y) (x y : X.decomp r) :
    η.val (↑(x*y) : G) = η.val x + η.val y := right_kernel η (sp x.property) y

theorem new_term_closed (sp : X.Split σ.ker r) (η : Y) (pr : Primitive X S σ ρ χ c η.val α)
    (err : LocalError X σ ρ c r b) (x y z : X.decomp r) :
    let w : X.decomp r → X.decomp r → A := restrict₂ X r α + cup X σ ρ χ r b η.val
    w y z - w (x*y) z + w x (y*z) - w x y = 0 := by
  have he := pr.eq x y z
  have hx : σ x = 1 := sp x.property
  have hy : σ y = 1 := sp y.property
  simp [ev,hx,hy] at he
  have hb := err x y
  simp [hx] at hb
  have evb := congrArg (η.val z) hb
  simp only [map_add,map_sub,map_neg] at evb
  rw [split_cup (ρ := ρ) (χ := χ) (b := b) sp η.val]
  dsimp only [Pi.add_apply,restrict₂]
  rw [local_add sp η,LinearMap.add_apply]
  simp only [Subgroup.coe_mul]
  linear_combination he + evb

theorem new_invariant_zero (sp : X.Split σ.ker r) (out : X.prime r ∉ S)
    (η : Y) (pr : Primitive X S σ ρ χ c η.val α) (err : LocalError X σ ρ c r b)
    (lc : IsLocallyConstant b) (un : UnramLocal X r b)
    (cd : UnramifiedInvariant X r inv) :
    inv r (restrict₂ X r α + cup X σ ρ χ r b η.val) = 0 := by
  refine cd _ ?_ ?_ (new_term_closed sp η pr err)
  · rw [split_cup (ρ := ρ) (χ := χ) (b := b) sp η.val]
    have a := pr.lc.comp_continuous (show Continuous (fun t : X.decomp r × X.decomp r =>
      ((t.1 : G),(t.2 : G))) from (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    have h := lc_pair (lc.comp_continuous (continuous_fst : Continuous (Prod.fst : X.decomp r × X.decomp r → X.decomp r)))
      (η.property.1.comp_continuous (continuous_subtype_val.comp (continuous_snd : Continuous
        (Prod.snd : X.decomp r × X.decomp r → X.decomp r))))
      (fun v f => f v)
    exact lc_pair a h (· + ·)
  · rw [split_cup (ρ := ρ) (χ := χ) (b := b) sp η.val]
    intro a ha x y
    have hy := local_add sp η y a
    rw [η.property.2.2 r out _ ha,add_zero] at hy
    rw [Subgroup.coe_mul] at hy
    have u := pr.support r out _ ha x y
    simp only [Pi.add_apply,restrict₂,un a ha,hy,Subgroup.coe_mul,u.1,u.2,and_self]

#print axioms split_cup
#print axioms new_term_closed
#print axioms new_invariant_zero
end NewProof.Inertia
end
