module

public import TraceZeroAlternatingScalar433
public import TraceZeroJetShearParts433
public import Mathlib.Tactic.LinearCombination

@[expose] public section


/-! Uniqueness of the bracket functional and trace coefficient uses
the literal matrix units and the literal commutator generators. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime] [CharP k p]

local notation "P" => ZMod p
local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "Tr" => Algebra.trace P k
local notation "br" => traceZeroMatBracket433

local instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
attribute [local instance] ZMod.algebra
local instance : Module P sl := Module.restrictScalars P k sl

private def traceZeroTestUnit433 (i j : I) (hij : i ≠ j) (a : k) : sl :=
  ⟨Matrix.single i j a, Matrix.trace_single_eq_of_ne i j a hij⟩

omit [Fintype k] in
theorem traceZeroBracketAndTrace_unit_value433 (i j : I) (hij : i ≠ j)
    (A : Mat) (c a : k) :
    traceZeroBracketAndTrace433 p A c (traceZeroTestUnit433 i j hij a) (traceZeroTestUnit433 j i hij.symm 1) =
      Tr ((A i i - A j j + c) * a) := by
  unfold traceZeroBracketAndTrace433
  dsimp only [traceZeroTestUnit433]
  simp only [Matrix.single_mul_single_same, one_mul, mul_one, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.trace_single_mul, Matrix.trace_single_eq_same, smul_eq_mul]
  rw [← map_add, mul_comm a (A i i), mul_comm a (A j j), ← sub_mul, ← add_mul]

theorem traceZeroBracketAndTrace_unique433 (i₀ : I)
    (hrank : 3 ≤ Fintype.card I ∨ (2 : k) ≠ 0)
    (A B : Mat) (c d : k) (hc : (2 : k) = 0 ∨ c = 0) (hd : (2 : k) = 0 ∨ d = 0)
    (h : ∀ X Y : sl, traceZeroBracketAndTrace433 p A c X Y = traceZeroBracketAndTrace433 p B d X Y) :
    c = d ∧ q A = q B := by
  have hcd : c = d := by
    rcases hrank with hn | htwo
    · have hNontrivial : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨j, hj⟩ := @exists_ne I hNontrivial i₀
      obtain ⟨r, hri, hrj⟩ := matrix_exists_third_index433 hn hj.symm
      have heq (i j : I) (hij : i ≠ j) :
          A i i - A j j + c = B i i - B j j + d := by
        apply sub_eq_zero.mp
        apply traceZeroPrimeTrace_mul_separates433 p
        intro a
        have hh := h (traceZeroTestUnit433 i j hij a) (traceZeroTestUnit433 j i hij.symm 1)
        rw [traceZeroBracketAndTrace_unit_value433, traceZeroBracketAndTrace_unit_value433] at hh
        rw [sub_mul, map_sub, hh, sub_self]
      linear_combination heq i₀ j hj.symm + heq j r hrj.symm - heq i₀ r hri.symm
    · rw [hc.resolve_left htwo, hd.resolve_left htwo]
  subst d
  refine ⟨rfl, ?_⟩
  let e := traceZeroPrimePairing433 (k := k) p i₀
  let f : sl →+ P := (e (q A) - e (q B)).toAddMonoidHom
  have hbr (X Y : sl) : f (br X Y) = 0 := by
    change traceZeroPrimePairing433 p i₀ (Submodule.Quotient.mk A) (br X Y) -
      traceZeroPrimePairing433 p i₀ (Submodule.Quotient.mk B) (br X Y) = 0
    rw [traceZeroPrimePairing_mk433, traceZeroPrimePairing_mk433, sub_eq_zero]
    have hv := h X Y
    unfold traceZeroBracketAndTrace433 at hv
    exact add_right_cancel hv
  have hsub : Set.range (fun xy : sl × sl => br xy.1 xy.2) ⊆ f.ker := by
    rintro _ ⟨⟨X, Y⟩, rfl⟩
    exact hbr X Y
  let eI : Nonempty I := ⟨i₀⟩
  have hClosure := (AddSubgroup.closure_le f.ker).mpr hsub
  rw [@traceZeroMatBracket_closure_eq_top433 k I _ _ _ eI hrank] at hClosure
  apply e.injective
  ext X
  have hz : X ∈ f.ker := hClosure (show X ∈ (⊤ : AddSubgroup sl) from trivial)
  change e (q A) X - e (q B) X = 0 at hz
  exact sub_eq_zero.mp hz

#print axioms traceZeroBracketAndTrace_unit_value433
#print axioms traceZeroBracketAndTrace_unique433

end LiftingAudit
