module

public import TraceZeroOddSemilinearElimination433
public import TraceZeroFrobeniusTangencySplit433
public import FiniteFieldOddFrobeniusDegree433

@[expose] public section


/-! In odd characteristic a root-tangent lower-field linear map on the
original matrix spaces is already upper-field linear. -/

noncomputable section

namespace LiftingAudit

open Matrix FiniteField ElementaryTraceDualQuotient

set_option Elab.async false
set_option quotPrecheck false

variable {k I : Type*} [Field k] [Fintype k] [Fintype I] [DecidableEq I]

local notation "Mat" => Matrix I I k
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "Q" => Mat ⧸ traceZeroScalarLine k I

theorem traceZeroOddSemilinear_zero433 {m : ℕ}
    (i₀ : I) (h₂ : (2 : k) ≠ 0) (hm : 3 ≤ m) (hcard : 2 * m + 3 ≤ Fintype.card k)
    (τ : k →+* k) (hτ : ∀ x : k, τ x = x ^ m) (B : sl →ₛₗ[τ] Q)
    (hB : ∀ X : sl, (X : Mat) ∈ traceZeroMatrixRoots I k →
      B X ∈ (traceZeroScalarQuotientBracket (X : Mat)).range) : B = 0 := by
  let _ : Nonempty I := ⟨i₀⟩
  let H : AddSubgroup Mat := B.toAddMonoidHom.ker.map (sl).subtype.toAddMonoidHom
  have hIncl : AddSubgroup.closure (traceZeroMatrixRoots I k) ≤ H := by
    apply (AddSubgroup.closure_le H).mpr
    intro X hX
    refine ⟨⟨X, hX.1⟩, ?_, rfl⟩
    exact traceZeroOddSemilinear_kills_root433 i₀ h₂ hm hcard τ hτ B hB ⟨X, hX.1⟩ hX
  rw [traceZeroMatrixRoots_additive_span433] at hIncl
  ext X
  obtain ⟨Y, hY, hy⟩ := hIncl X.property
  have he : Y = X := Subtype.ext hy
  exact he ▸ hY

variable {F : Type*} [Field F] [Fintype F] [Algebra F k]

local notation "D" => Fin (Module.finrank F k)
local notation "σ" i:max => (frobeniusAlgHom F k ^ (Fin.val i)).toRingHom
local notation "U" => RestrictScalars F k sl
local notation "V" => RestrictScalars F k Q
local notation "u" => RestrictScalars.addEquiv F k sl
local notation "v" => RestrictScalars.addEquiv F k Q

attribute [local instance] RestrictScalars.moduleOrig

theorem traceZeroOddRootTangentLinear433
    (i₀ : I) (h₂ : (2 : k) ≠ 0) (hF : 3 ≤ Fintype.card F)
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
    obtain ⟨hm, hc⟩ := finiteFieldOddFrobeniusDegree433 F k hF i hi
    exact traceZeroOddSemilinear_zero433 i₀ h₂ hm hc (σ i)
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

#print axioms traceZeroOddSemilinear_zero433
#print axioms traceZeroOddRootTangentLinear433

end LiftingAudit
