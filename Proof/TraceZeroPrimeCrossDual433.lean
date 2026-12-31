module

public import TruncatedSquareScalarDualPairing433

@[expose] public section


/-! The crossed prime-field trace pairing is perfect on the two
original matrix coordinates. -/

noncomputable section

namespace LiftingAudit

open Matrix TruncatedPolynomialCube433

set_option Elab.async false
set_option maxHeartbeats 1000000
set_option quotPrecheck false

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Matrix I I k ⧸ traceZeroScalarLine k I
local notation "Js" => sl × sl
local notation "Jq" => Q × Q

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra
local instance : Module P sl := Module.restrictScalars P k sl

def traceZeroPrimeCrossDual433 (i₀ : I) : Jq ≃+ (Js →ₗ[P] P) where
  toFun d :=
    (traceZeroPrimePairing433 p i₀ d.1).comp (LinearMap.snd P sl sl) +
      (traceZeroPrimePairing433 p i₀ d.2).comp (LinearMap.fst P sl sl)
  invFun h :=
    ((traceZeroPrimePairing433 p i₀).symm (h.comp (LinearMap.inr P sl sl)),
      (traceZeroPrimePairing433 p i₀).symm (h.comp (LinearMap.inl P sl sl)))
  left_inv d := by
    apply Prod.ext
    · apply (traceZeroPrimePairing433 p i₀).injective
      rw [AddEquiv.apply_symm_apply]
      apply LinearMap.ext
      intro x
      change traceZeroPrimePairing433 p i₀ d.1 x +
        traceZeroPrimePairing433 p i₀ d.2 0 = traceZeroPrimePairing433 p i₀ d.1 x
      rw [map_zero, add_zero]
    · apply (traceZeroPrimePairing433 p i₀).injective
      rw [AddEquiv.apply_symm_apply]
      apply LinearMap.ext
      intro x
      change traceZeroPrimePairing433 p i₀ d.1 0 +
        traceZeroPrimePairing433 p i₀ d.2 x = traceZeroPrimePairing433 p i₀ d.2 x
      rw [map_zero, zero_add]
  right_inv h := by
    apply LinearMap.ext
    intro x
    change (traceZeroPrimePairing433 p i₀)
        ((traceZeroPrimePairing433 p i₀).symm (h.comp (LinearMap.inr P sl sl))) x.2 +
      (traceZeroPrimePairing433 p i₀)
        ((traceZeroPrimePairing433 p i₀).symm (h.comp (LinearMap.inl P sl sl))) x.1 = h x
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    change h (0, x.2) + h (x.1, 0) = h x
    rw [← map_add]
    congr 1
    exact Prod.ext (zero_add _) (add_zero _)
  map_add' a b := by
    apply LinearMap.ext
    intro x
    change traceZeroPrimePairing433 p i₀ (a.1 + b.1) x.2 +
      traceZeroPrimePairing433 p i₀ (a.2 + b.2) x.1 =
        (traceZeroPrimePairing433 p i₀ a.1 x.2 + traceZeroPrimePairing433 p i₀ a.2 x.1) +
          (traceZeroPrimePairing433 p i₀ b.1 x.2 + traceZeroPrimePairing433 p i₀ b.2 x.1)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, add_add_add_comm]

theorem traceZeroPrimeCrossDual_apply433 (i₀ : I) (d : Jq) (x : Js) :
    traceZeroPrimeCrossDual433 p i₀ d x =
      traceZeroPrimePairing433 p i₀ d.1 x.2 + traceZeroPrimePairing433 p i₀ d.2 x.1 := rfl

#print axioms traceZeroPrimeCrossDual433
#print axioms traceZeroPrimeCrossDual_apply433

end LiftingAudit
