module

public import TraceZeroOddRankTwoNormalForm433
public import TraceZeroTangentFormulaSufficient433

@[expose] public section


/-! Proposition 4.1 in odd characteristic and rank two, on the
original trace-zero space and scalar quotient. -/

noncomputable section

namespace LiftingAudit

open Matrix

set_option Elab.async false
set_option quotPrecheck false

variable {F k : Type*} [Field F] [Fintype F] [Field k] [Fintype k] [Algebra F k]

local notation "Mat" => Matrix (Fin 2) (Fin 2) k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k (Fin 2)
local notation "q" => Submodule.mkQ (traceZeroScalarLine k (Fin 2))
local notation "U" => RestrictScalars F k sl
local notation "V" => RestrictScalars F k Q
local notation "u" => RestrictScalars.addEquiv F k sl
local notation "v" => RestrictScalars.addEquiv F k Q

theorem traceZeroOddRankTwoRootTangentIff433 (h₂ : (2 : k) ≠ 0) (hF : 3 ≤ Fintype.card F)
    (hk : 5 ≤ Fintype.card k) (T : U →ₗ[F] V) :
    (∀ X : U, (u X : Mat) ∈ traceZeroMatrixRoots (Fin 2) k →
      v (T X) ∈ (traceZeroScalarQuotientBracket (u X : Mat)).range) ↔
      ∃ W : Mat, ∃ a : k, ∀ X : U,
        v (T X) = q ((u X : Mat) * W - W * (u X : Mat) + a • (u X : Mat)) := by
  constructor
  · intro hT
    obtain ⟨L, hL⟩ := traceZeroOddRootTangentLinear433 (F := F) (k := k) (I := Fin 2) 0 h₂ hF T hT
    have hT' (X : sl) (hX : (X : Mat) ∈ traceZeroMatrixRoots (Fin 2) k) :
        L X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range := by
      have hh := hL ((u).symm X)
      rw [AddEquiv.apply_symm_apply] at hh
      rw [← hh]
      simpa only [AddEquiv.apply_symm_apply] using hT ((u).symm X) (by rwa [AddEquiv.apply_symm_apply])
    obtain ⟨W, a, h⟩ := traceZeroOddRankTwoLinearNormalForm433 h₂ hk L hT'
    exact ⟨W, a, fun X => (hL X).trans (h (u X))⟩
  · rintro ⟨W, a, h⟩ X hX
    rw [h]
    exact traceZeroTangentFormulaSufficient433 (u X : Mat) W hX.2.2 a

#print axioms traceZeroOddRankTwoRootTangentIff433

end LiftingAudit
