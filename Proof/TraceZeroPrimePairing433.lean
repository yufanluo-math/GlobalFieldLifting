module

public import TraceZeroRootTangentAnnihilator433
public import TraceCompositionDual433
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod

@[expose] public section


/-! The actual matrix pairing followed by field trace identifies the
scalar quotient with the dual over the prime field. Its annihilator
of a root centralizer is unchanged by taking field trace. -/

noncomputable section

namespace LiftingAudit

open Matrix ElementaryTraceDualQuotient

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "Tr" => Algebra.trace P k

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra
local instance : Module P sl := Module.restrictScalars P k sl
local instance : IsScalarTower P k sl := IsScalarTower.restrictScalars P k sl

omit [Fintype I] [DecidableEq I] in
theorem traceZeroPrimeTrace_mul_separates433 (a : k) (h : ∀ b : k, Tr (a * b) = 0) :
    a = 0 := by
  let e := (Algebra.traceForm P k).toDual (traceForm_nondegenerate P k)
  apply e.injective
  rw [map_zero]
  ext b
  exact h b

def traceZeroPrimePairing433 (i₀ : I) : Q ≃+ (sl →ₗ[P] P) :=
  (quotientScalarsEquivTraceDual (R := k) i₀).toAddEquiv.trans traceCompositionDual433

theorem traceZeroPrimePairing_apply433 (i₀ : I) (A : Q) (X : sl) :
    traceZeroPrimePairing433 p i₀ A X = Tr (quotientScalarsEquivTraceDual i₀ A X) := rfl

theorem traceZeroPrimePairing_mk433 (i₀ : I) (A : Mat) (X : sl) :
    traceZeroPrimePairing433 p i₀ (Submodule.Quotient.mk A) X = Tr ((X.1 * A).trace) := by
  rw [traceZeroPrimePairing_apply433, quotientScalarsEquivTraceDual_apply]

theorem traceZeroPrimePairing_tangent_iff433 (i₀ : I) (N : sl) (A : Q) :
    A ∈ (traceZeroScalarQuotientBracket (N : Mat)).range ↔
      ∀ X : sl, X.1 * N.1 = N.1 * X.1 → traceZeroPrimePairing433 p i₀ A X = 0 := by
  rw [traceZeroRootTangentAnnihilator433 i₀ N A]
  constructor
  · intro h X hX
    rw [traceZeroPrimePairing_apply433, h X hX, map_zero]
  · intro h X hX
    apply traceZeroPrimeTrace_mul_separates433 p
    intro b
    have hb : (b • X : sl).1 * N.1 = N.1 * (b • X : sl).1 := by
      change (b • X.1) * N.1 = N.1 * (b • X.1)
      rw [Matrix.smul_mul, Matrix.mul_smul, hX]
    have hz := h (b • X) hb
    rw [traceZeroPrimePairing_apply433, map_smul, smul_eq_mul, mul_comm] at hz
    exact hz

#print axioms traceZeroPrimeTrace_mul_separates433
#print axioms traceZeroPrimePairing_mk433
#print axioms traceZeroPrimePairing_tangent_iff433

end LiftingAudit
