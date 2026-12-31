module

public import GroundTheory.LocalFields.WildInertia

@[expose] public section


/-! The actual mod-n unramified scalar character and its normalized values. -/

noncomputable section

namespace LiftingAudit

open GroundTheory.LocalField GroundTheory.LocalField.Abstract ValuativeRel

variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- The projection of the actual unramified degree to the scalar ring. -/
def localUnramifiedScalar (n : ℕ+) (g : Gal(Ω/K)) : ZMod n :=
  ProfiniteInteger.proj n (Multiplicative.toAdd (unramifiedDegree K Ω g))

theorem localUnramifiedScalar_locallyConstant (n : ℕ+) :
    IsLocallyConstant (localUnramifiedScalar (K := K) (Ω := Ω) n) :=
  (IsLocallyConstant.of_discrete (id : ZMod n → ZMod n)).comp_continuous
    ((ProfiniteInteger.continuous_proj n).comp (continuous_toAdd.comp continuous_unramifiedDegree))

theorem localUnramifiedScalar_mul (n : ℕ+) (g h : Gal(Ω/K)) :
    localUnramifiedScalar n (g * h) = localUnramifiedScalar n g + localUnramifiedScalar n h := by
  unfold localUnramifiedScalar
  rw [map_mul]
  exact (ProfiniteInteger.proj n).map_add _ _

theorem localUnramifiedScalar_inertia (n : ℕ+) (g : Gal(Ω/K)) (hg : g ∈ inertiaGroup K Ω) :
    localUnramifiedScalar n g = 0 := by
  have hd : unramifiedDegree K Ω g = 1 := by
    rwa [inertiaGroup, ← ker_unramifiedDegree] at hg
  unfold localUnramifiedScalar
  rw [hd]
  exact (ProfiniteInteger.proj n).map_zero

theorem localUnramifiedScalar_frobenius (n : ℕ+) (g : Gal(Ω/K))
    (hg : unramifiedDegree K Ω g = Multiplicative.ofAdd 1) : localUnramifiedScalar n g = 1 := by
  unfold localUnramifiedScalar
  rw [hg]
  exact (ProfiniteInteger.proj n).map_one

#print axioms localUnramifiedScalar_locallyConstant
#print axioms localUnramifiedScalar_mul
#print axioms localUnramifiedScalar_inertia
#print axioms localUnramifiedScalar_frobenius

end LiftingAudit
