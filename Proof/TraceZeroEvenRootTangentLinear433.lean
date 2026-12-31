module

public import TraceZeroEvenSemilinearElimination433
public import TraceZeroFrobeniusTangencySplit433

@[expose] public section


/-! In residue characteristic two and dimension at least three, the
same original root tests eliminate every nonconstant Frobenius piece. -/

noncomputable section

namespace LiftingAudit

open Matrix FiniteField

set_option Elab.async false
set_option quotPrecheck false

variable {F k I : Type*} [Field F] [Fintype F] [Field k] [Fintype k] [Algebra F k]
  [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I
local notation "D" => Fin (Module.finrank F k)
local notation "σ" i:max => (frobeniusAlgHom F k ^ (Fin.val i)).toRingHom
local notation "U" => RestrictScalars F k sl
local notation "V" => RestrictScalars F k Q
local notation "u" => RestrictScalars.addEquiv F k sl
local notation "v" => RestrictScalars.addEquiv F k Q

attribute [local instance] RestrictScalars.moduleOrig

theorem traceZeroEvenRootTangentLinear433
    (i₀ : I) (hn : 3 ≤ Fintype.card I) (h₂ : (2 : k) = 0)
    (hF : Fintype.card F = 2) (hk : 8 ≤ Fintype.card k)
    (T : U →ₗ[F] V)
    (hT : ∀ X : U, (u X : Mat) ∈ traceZeroMatrixRoots I k →
      v (T X) ∈ (traceZeroScalarQuotientBracket (u X : Mat)).range) :
    ∃ L : sl →ₗ[k] Q, ∀ X : U, v (T X) = L (u X) := by
  obtain ⟨b, hb, ht⟩ := traceZeroFrobeniusTangencySplit433 (F := F) (k := k) (I := I) T hT
  let B (i : D) : sl →ₛₗ[(σ i)] Q :=
    { toFun := fun X => v (b i ((u).symm X))
      map_add' := fun X Y => map_add (b i) X Y
      map_smul' := fun a X => map_smulₛₗ (b i) a X }
  have hZero (i : D) (hi : 0 < i.val) : B i = 0 := by
    obtain ⟨hm, hc, _⟩ := finiteFieldEvenFrobeniusBounds433 F k hF hk i hi
    exact traceZeroEvenSemilinear_zero433 i₀ hn h₂ hm hc (σ i)
      (finiteFieldFrobeniusRing_apply433 i) (B i) (fun X hX => ht ((u).symm X) hX i)
  let i₁ : D := ⟨0, Module.finrank_pos⟩
  have hId (a : k) : (σ i₁) a = a := by
    change ((frobeniusAlgHom F k ^ 0).toRingHom) a = a
    rw [pow_zero]
    rfl
  let L : sl →ₗ[k] Q :=
    { toFun := B i₁
      map_add' := map_add (B i₁)
      map_smul' := fun a X => by
        change B i₁ (a • X) = a • B i₁ X
        rw [map_smulₛₗ, hId] }
  refine ⟨L, ?_⟩
  intro X
  change v (T X) = B i₁ (u X)
  rw [hb, Finset.sum_eq_single i₁]
  · rfl
  · intro i _ hi
    have hip : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    exact DFunLike.congr_fun (hZero i hip) (u X)
  · intro hi
    exact (hi (Finset.mem_univ i₁)).elim

#print axioms traceZeroEvenRootTangentLinear433

end LiftingAudit
