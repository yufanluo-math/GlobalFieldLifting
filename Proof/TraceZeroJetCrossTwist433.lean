module

public import TraceZeroJetTraceCross433
public import TraceZeroAlternatingEquivariance433

@[expose] public section


/-! The same scalar cross term is equivariant under the actual residual
jet action and the full prime-field cyclotomic twist. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Jet" => sl × sl

/-- The map `(X,Y) ↦ (sXs⁻¹,sYs⁻¹+[c,sXs⁻¹])` in the original matrix coordinates. -/
def traceZeroActualJetAction433 (s : GL I k) (c : Mat) (x : Jet) : Jet :=
  traceZeroFullJetShear433 c (traceZeroAdjoint433 s x.1, traceZeroAdjoint433 s x.2)

@[simp]
theorem traceZeroActualJetAction_fst433 (s : GL I k) (c : Mat) (x : Jet) :
    (traceZeroActualJetAction433 s c x).1 = traceZeroAdjoint433 s x.1 := rfl

variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "Tr" => Algebra.trace P k

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra

omit [Fact (Nat.Prime p)] in
theorem traceZeroJetTraceCross_conj433 (s : GL I k) (μ : k) (x y : Jet) :
    traceZeroJetTraceCross433 p μ (traceZeroAdjoint433 s x.1, traceZeroAdjoint433 s x.2)
      (traceZeroAdjoint433 s y.1, traceZeroAdjoint433 s y.2) =
      traceZeroJetTraceCross433 p μ x y := by
  change Tr (μ * (traceZeroMatrixConj433 s x.1.1 * traceZeroMatrixConj433 s y.2.1 +
    traceZeroMatrixConj433 s x.2.1 * traceZeroMatrixConj433 s y.1.1).trace) =
    Tr (μ * (x.1.1 * y.2.1 + x.2.1 * y.1.1).trace)
  simp only [Matrix.trace_add, traceZeroMatrixConj_mul433, traceZeroMatrixConj_trace433]

theorem traceZeroJetTraceCross_twisted433 {G : Type*} [Group G]
    (ρ : G →* GL I k) (c : G → Mat) (χ : G →* Pˣ) (μ : k) (hμ : p = 2 ∨ μ = 0)
    (g : G) (x y : Jet) :
    traceZeroJetTraceCross433 p μ (traceZeroActualJetAction433 (ρ g) (c g) x)
      (traceZeroActualJetAction433 (ρ g) (c g) y) =
        (χ g).val * traceZeroJetTraceCross433 p μ x y := by
  simp only [traceZeroActualJetAction433, traceZeroJetTraceCross_shear433, traceZeroJetTraceCross_conj433]
  rcases hμ with hp | hzero
  · subst p
    have hχ : χ g = 1 := Subsingleton.elim _ _
    rw [hχ, Units.val_one, one_mul]
  · simp [traceZeroJetTraceCross433, hzero]

#print axioms traceZeroJetTraceCross_conj433
#print axioms traceZeroJetTraceCross_twisted433

end LiftingAudit
