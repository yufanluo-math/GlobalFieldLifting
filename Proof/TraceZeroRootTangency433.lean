module

public import TraceZeroHigherRankLinearNormalForm433
public import TraceZeroOddRankTwoRootTangentIff433
public import TraceZeroEvenRootTangentLinear433

@[expose] public section


/-! Both directions of the manuscript's root-tangency proposition on
the original trace-zero matrices and scalar quotient. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option quotPrecheck false

variable {F k I : Type*} [Field F] [Fintype F] [Field k] [Fintype k] [Algebra F k]
  [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "q" => Submodule.mkQ (traceZeroScalarLine k I)
local notation "U" => RestrictScalars F k sl
local notation "V" => RestrictScalars F k Q
local notation "u" => RestrictScalars.addEquiv F k sl
local notation "v" => RestrictScalars.addEquiv F k Q

theorem traceZeroHigherRankRootTangentIff433 (o : I) (hn : 3 ≤ Fintype.card I)
    (h : ((2 : k) ≠ 0 ∧ 3 ≤ Fintype.card F ∧ 5 ≤ Fintype.card k) ∨
      ((2 : k) = 0 ∧ Fintype.card F = 2 ∧ 8 ≤ Fintype.card k)) (T : U →ₗ[F] V) :
    (∀ X : U, (u X : Mat) ∈ traceZeroMatrixRoots I k →
      v (T X) ∈ (traceZeroScalarQuotientBracket (u X : Mat)).range) ↔
      ∃ A : Mat, ∃ a : k, ∀ X : U,
        v (T X) = q ((u X : Mat) * A - A * (u X : Mat) + a • (u X : Mat)) := by
  constructor
  · intro hT
    obtain ⟨L, hL⟩ : ∃ L : sl →ₗ[k] Q, ∀ X : U, v (T X) = L (u X) := by
      rcases h with ⟨h₂, hF, _⟩ | ⟨h₂, hF, hk⟩
      · exact traceZeroOddRootTangentLinear433 o h₂ hF T hT
      · exact traceZeroEvenRootTangentLinear433 o hn h₂ hF hk T hT
    have hk : 4 ≤ Fintype.card k := by
      rcases h with ⟨_, _, hk⟩ | ⟨_, _, hk⟩ <;> omega
    have hRoots (X : sl) (hX : (X : Mat) ∈ traceZeroMatrixRoots I k) :
        L X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range := by
      have hLX := hL ((u).symm X)
      rw [AddEquiv.apply_symm_apply] at hLX
      rw [← hLX]
      simpa only [AddEquiv.apply_symm_apply] using hT ((u).symm X) (by rwa [AddEquiv.apply_symm_apply])
    obtain ⟨A, a, hA⟩ := traceZeroHigherRankLinearNormalForm433 o hn hk L hRoots
    exact ⟨A, a, fun X => (hL X).trans (hA (u X))⟩
  · rintro ⟨A, a, hA⟩ X hX
    rw [hA]
    exact traceZeroTangentFormulaSufficient433 (u X : Mat) A hX.2.2 a

omit [Fintype I] [DecidableEq I] in
theorem traceZeroRootTangency433 (n : ℕ)
    (h : ((2 : k) ≠ 0 ∧ 3 ≤ Fintype.card F ∧ 5 ≤ Fintype.card k ∧ 2 ≤ n) ∨
      ((2 : k) = 0 ∧ Fintype.card F = 2 ∧ 8 ≤ Fintype.card k ∧ 3 ≤ n))
    (T : RestrictScalars F k (LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)) →ₗ[F]
      RestrictScalars F k (Matrix (Fin n) (Fin n) k ⧸ traceZeroScalarLine k (Fin n))) :
    let toTrace := RestrictScalars.addEquiv F k (LinearMap.ker (Matrix.traceLinearMap (Fin n) k k))
    let toQuot := RestrictScalars.addEquiv F k (Matrix (Fin n) (Fin n) k ⧸ traceZeroScalarLine k (Fin n))
    let project := Submodule.mkQ (traceZeroScalarLine k (Fin n))
    (∀ X, (toTrace X : Matrix (Fin n) (Fin n) k) ∈ traceZeroMatrixRoots (Fin n) k →
      toQuot (T X) ∈ (traceZeroScalarQuotientBracket (toTrace X : Matrix (Fin n) (Fin n) k)).range) ↔
      ∃ A : Matrix (Fin n) (Fin n) k, ∃ a : k, ∀ X,
        toQuot (T X) = project ((toTrace X : Matrix (Fin n) (Fin n) k) * A - A * (toTrace X : Matrix (Fin n) (Fin n) k) + a • (toTrace X : Matrix (Fin n) (Fin n) k)) := by
  by_cases hn : 3 ≤ n
  · have hIndex : 3 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
    have hField : ((2 : k) ≠ 0 ∧ 3 ≤ Fintype.card F ∧ 5 ≤ Fintype.card k) ∨
        ((2 : k) = 0 ∧ Fintype.card F = 2 ∧ 8 ≤ Fintype.card k) := by
      rcases h with ⟨h₂, hF, hk, _⟩ | ⟨h₂, hF, hk, _⟩
      · exact Or.inl ⟨h₂, hF, hk⟩
      · exact Or.inr ⟨h₂, hF, hk⟩
    exact traceZeroHigherRankRootTangentIff433 ⟨0, by omega⟩ hIndex hField T
  · rcases h with ⟨h₂, hF, hk, hlow⟩ | ⟨_, _, _, hlow⟩
    · have heq : n = 2 := by omega
      subst n
      exact traceZeroOddRankTwoRootTangentIff433 h₂ hF hk T
    · exact (hn hlow).elim

#print axioms traceZeroHigherRankRootTangentIff433
#print axioms traceZeroRootTangency433

end LiftingAudit
