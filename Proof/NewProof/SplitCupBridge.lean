module

public import NewProof.SplitCupFormula
public import NewProof.InertiaUnramified

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Both split-prime pairing interfaces are realized by the same
calculation, with the same sign convention. -/
noncomputable section
namespace NewProof.SplitCup
open NewProof.Moving

variable {G P B H M : Type} [Group G] [TopologicalSpace G] {X : Sites G P B} {r : B}
  {p m : ℕ} {inv : (X.decomp r → X.decomp r → ZMod m) →ₗ[ZMod m] ZMod m}
  {c : Coordinates X r m} [AddCommGroup M] [Module (ZMod m) M]
local notation "A" => ZMod m
local notation "D" => X.decomp r

open NewProof.Inertia
variable {Γ : Type} [Group Γ] {σ : G →* Γ} {χ : Γ →* (ZMod m)ˣ}
    {S : Finset P} {ρ : Γ →* (M ≃ₗ[ZMod m] M)}

def localDual {ψ : G → (M →ₗ[A] A)} (lc : IsLocallyConstant ψ)
    (add : ∀ x y : D, ψ (↑(x*y)) = ψ x + ψ y) : LocalHom X r (M →ₗ[A] A) where
  val x := ψ x
  lc := lc.comp_continuous continuous_subtype_val
  add := add

variable [Fact p.Prime] [NeZero m]

theorem cup [Finite M] (h : Facts X r p m inv) (sp : X.Split σ.ker r)
    (η : tests X σ ρ χ S) (f : LocalHom X r M)
    (ok : m = p ∨ f.val (atInertia X r) = 0 ∨ η.val (X.τ r) = 0) :
    inv (Inertia.cup X σ ρ χ r f.val η.val) =
    η.val (X.τ r) (f.val (atFrob X r)) - η.val (X.φ r) (f.val (atInertia X r)) := by
  rw [split_cup (ρ := ρ) (χ := χ) (b := f.val) sp η.val]
  exact mixed h f (localDual η.property.1 (local_add sp η)) ok

def pairing [Finite Γ] (inv : Invariants X m)
    (h : ∀ r, X.prime r ∉ S → X.Split σ.ker r → Facts X r p m (inv r))
    (χ : Γ →* (ZMod m)ˣ) : SplitPairing X σ χ p S where
  coords r out sp := (h r out sp).coord
  inv r f ψ := inv r (fun x y => ψ y (f.val x))
  mixed r out sp f ψ hd ok := by
    have add (x y : X.decomp r) : ψ (↑(x*y)) = ψ x + ψ y :=
      hd.onKernel _ _ (sp x.property) (sp y.property)
    exact mixed (h r out sp) f (localDual hd.lc add) ok

#print axioms cup
#print axioms pairing
end NewProof.SplitCup
end
