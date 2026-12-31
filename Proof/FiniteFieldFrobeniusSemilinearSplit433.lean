module

public import FiniteFieldFrobeniusEndBasis433

@[expose] public section


/-! Decompose a lower-field linear map into the Frobenius-semilinear
pieces used before the root-tangency coefficient tests. -/

noncomputable section

namespace LiftingAudit

open FiniteField

set_option Elab.async false
set_option quotPrecheck false

variable {F k U V A B : Type*} [Field F] [Fintype F] [Field k] [Finite k] [Algebra F k]
  [AddCommGroup U] [Module F U] [Module k U] [IsScalarTower F k U]
  [AddCommGroup V] [Module F V] [Module k V] [IsScalarTower F k V]
  [Fintype A] [Fintype B]

local notation "D" => Fin (Module.finrank F k)
local notation "σ" i:max => (frobeniusAlgHom F k ^ (Fin.val i)).toRingHom

omit [Finite k] in
theorem finiteFieldFrobeniusRing_apply433 (i : D) (x : k) :
    (σ i) x = x ^ (Fintype.card F ^ i.val) := by
  change (frobeniusAlgHom F k ^ i.val) x = _
  simp only [AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate]

private def finiteFieldFrobeniusCoord433 (b : Module.Basis B k V)
    (g : k →ₗ[F] V) (j : B) : k →ₗ[F] k :=
  ((b.coord j).restrictScalars F).comp g

private def finiteFieldFrobeniusVectorCoeff433 (b : Module.Basis B k V)
    (g : k →ₗ[F] V) (i : D) : V :=
  ∑ j, (finiteFieldFrobeniusEndBasis433 F k).repr (finiteFieldFrobeniusCoord433 b g j) i • b j

private theorem finiteFieldFrobeniusVector_eval433 (b : Module.Basis B k V)
    (g : k →ₗ[F] V) (x : k) :
    g x = ∑ i : D, ((σ i) x) • finiteFieldFrobeniusVectorCoeff433 b g i := by
  calc
    g x = ∑ j, (finiteFieldFrobeniusCoord433 b g j x) • b j :=
      (b.sum_repr (g x)).symm
    _ = ∑ j, (∑ i : D,
        (finiteFieldFrobeniusEndBasis433 F k).repr (finiteFieldFrobeniusCoord433 b g j) i *
          (σ i) x) • b j := by
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (fun c : k => c • b j)
      simpa only [finiteFieldFrobeniusRing_apply433] using
          finiteFieldFrobenius_expansion433 F k (finiteFieldFrobeniusCoord433 b g j) x
    _ = _ := by
      simp only [finiteFieldFrobeniusVectorCoeff433, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]

private def finiteFieldFrobeniusAlongBasis433 (a : Module.Basis A k U) (f : U →ₗ[F] V)
    (j : A) : k →ₗ[F] V :=
  f.comp ((LinearMap.toSpanSingleton k U (a j)).restrictScalars F)

def finiteFieldFrobeniusSemilinearPiece433 (a : Module.Basis A k U) (b : Module.Basis B k V)
    (f : U →ₗ[F] V) (i : D) : U →ₛₗ[(σ i)] V where
  toFun x := ∑ j, (σ i) (a.coord j x) •
    finiteFieldFrobeniusVectorCoeff433 b (finiteFieldFrobeniusAlongBasis433 a f j) i
  map_add' x y := by
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, smul_eq_mul, map_mul, mul_smul]

theorem finiteFieldFrobeniusSemilinearSplit433 (a : Module.Basis A k U) (b : Module.Basis B k V)
    (f : U →ₗ[F] V) (x : U) :
    f x = ∑ i : D, finiteFieldFrobeniusSemilinearPiece433 a b f i x := by
  calc
    f x = ∑ j, finiteFieldFrobeniusAlongBasis433 a f j (a.coord j x) := by
      change f x = ∑ j, f (a.coord j x • a j)
      rw [← map_sum]
      exact congrArg f (a.sum_repr x).symm
    _ = ∑ j, ∑ i : D, (σ i) (a.coord j x) •
        finiteFieldFrobeniusVectorCoeff433 b (finiteFieldFrobeniusAlongBasis433 a f j) i := by
      apply Finset.sum_congr rfl
      intro j _
      exact finiteFieldFrobeniusVector_eval433 b (finiteFieldFrobeniusAlongBasis433 a f j)
        (a.coord j x)
    _ = _ := Finset.sum_comm

#print axioms finiteFieldFrobeniusRing_apply433
#print axioms finiteFieldFrobeniusSemilinearSplit433

end LiftingAudit
