module

public import Unconditional.FrobNormal
public import GlobalProof.CheboRestrict

@[expose] public section


/-!
# The qualitative function field Chebotarev theorem

Starting with a finite extension E/K, pass to the normal closure over the
chosen rational subfield. The normal closure need not be separable over
that subfield. The construction gives arbitrarily large norms, with the
specified automorphism itself at a suitable prolongation.
-/
noncomputable section
namespace GlobalProof.FF.Count
open IsLocalRing
open scoped Classical
variable {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 260000 in
theorem large (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (σ : Gal(E/K)) (N : ℕ) :
    ∃ (v : FinPrime K) (w : ValuationSubring E),
      w.comap (algebraMap K E) = v.val ∧ N < norm v ∧ Matches w σ (norm v) := by
  let R := RatFunc F
  letI : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  letI : IsScalarTower R K E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional R E := Module.Finite.trans (R:=R) (A:=K) (M:=E)
  let L := IntermediateField.normalClosure R E (AlgebraicClosure E)
  let τ := (σ.restrictScalars R).liftNormal L
  let j := algebraMap E L
  let i := j.comp (algebraMap K E)
  have ht (b : E) : τ (j b) = j (σ b) := (σ.restrictScalars R).liftNormal_commutes L b
  have hi (b : K) : τ (i b) = i b := by
    dsimp only [i,RingHom.comp_apply]
    rw [ht,σ.commutes]
  haveI : Infinite (RatFunc F) := RatFunc.transcendental_X.infinite
  haveI : Infinite K := Infinite.of_injective (algebraMap R K) (algebraMap R K).injective
  have hx : ∃ t, i t = algebraMap R L RatFunc.X :=
    ⟨algebraMap R K RatFunc.X,(IsScalarTower.algebraMap_apply R E L RatFunc.X).symm⟩
  obtain ⟨w,hv,hn,hm⟩ := normal (F:=F) τ i hi hx N
  let v : FinPrime K := ⟨w.comap i,hv⟩
  refine ⟨v, w.comap j, ValuationSubring.comap_comap _ _ _, hn,?_⟩
  intro z hz
  rw [Prolong.small_comap,map_sub,map_pow,← ht]
  exact hm _ hz

/-- No restriction on the enlargement of the constant field. -/
theorem rosen913A (F : Type) [Field F] [Finite F] [Algebra (RatFunc F) K] [FunctionField F K] :
    Rosen913A K := by
  intro E _ _ _ _ σ h
  obtain ⟨N,hN⟩ := (h.image norm).bddAbove
  obtain ⟨v,w,hw,hn,he⟩ := large F σ N
  exact hn.not_ge (hN ⟨v,⟨w,hw,1,by simpa only [Matches,one_mul, inv_one, mul_one] using he⟩,rfl⟩)

#print axioms large
#print axioms rosen913A
end GlobalProof.FF.Count
end
