module

public import FormalFrobeniusDerivation433
public import FractionFieldDerivation433

@[expose] public section


/-! An actual formal Jacobian kernel vector gives a derivation on the
fraction field of the given prime quotient. -/

open scoped BigOperators

noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open MvPowerSeries

variable {k σ J L : Type*} [Field k] [Fintype σ] [Field L]
variable (P : Ideal (MvPowerSeries σ k))
variable [Algebra (MvPowerSeries σ k ⧸ P) L] [IsFractionRing (MvPowerSeries σ k ⧸ P) L]
  [Algebra k L] [IsScalarTower k (MvPowerSeries σ k ⧸ P) L]

/-- Extend the derivation attached to an actual formal Jacobian kernel
vector to the fraction field, retaining the vector on the original variable
images. -/
def formalJacobianKernelDerivation433
    (F : J → MvPowerSeries σ k) (hP : P = Ideal.span (Set.range F)) (v : σ → L)
    (hv : ∀ j, (∑ i, algebraMap (MvPowerSeries σ k ⧸ P) L
      (Ideal.Quotient.mk P (pderiv (R := k) i (F j))) * v i) = 0) :
    {D : Derivation k L L // ∀ i : σ,
      D (algebraMap (MvPowerSeries σ k ⧸ P) L (Ideal.Quotient.mk P (X i))) = v i} := by
  classical
  let S := MvPowerSeries σ k
  let A := S ⧸ P
  let q : S →+* L := (algebraMap A L).comp (Ideal.Quotient.mk P)
  letI : Algebra S L := q.toAlgebra
  have hmap (s : S) : algebraMap S L s = algebraMap A L (Ideal.Quotient.mk P s) := rfl
  letI : IsScalarTower S A L := ⟨fun s a x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hb : s • Ideal.Quotient.mk P b = Ideal.Quotient.mk P (s * b) :=
      (Submodule.Quotient.mk_smul (P : Submodule S S) s b).symm
    rw [hb]
    simp only [Algebra.smul_def, hmap, map_mul, mul_assoc]⟩
  letI : IsScalarTower k S L := IsScalarTower.of_algebraMap_eq fun x =>
    IsScalarTower.algebraMap_apply k A L x
  let D : Derivation k S L := formalDerivationOfVariables433 v
  have hkill : ∀ f ∈ P, D f = 0 := by
    intro f hf
    rw [hP] at hf
    refine Submodule.span_induction (p := fun x _ => D x = 0) ?_ (map_zero D) ?_ ?_ hf
    · rintro _ ⟨j, rfl⟩
      change formalDerivationOfVariables433 v (F j) = 0
      rw [formalDerivationOfVariables433_apply]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (hv j)
      rw [Algebra.smul_def]
      exact congrArg (fun z : L => z * v i) (hmap (pderiv (R := k) i (F j)))
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro a x hx hDx
      have hxP : x ∈ P := hP.symm ▸ hx
      have hqx : q x = 0 := by
        change algebraMap A L (Ideal.Quotient.mk P x) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hxP, map_zero]
      change D (a * x) = 0
      rw [D.leibniz, hDx, smul_zero, zero_add, Algebra.smul_def]
      change q x * D a = 0
      rw [hqx, zero_mul]
  let Dq := derivationIdealQuotient433 P D hkill
  refine ⟨derivationFractionField433 Dq, fun i => ?_⟩
  rw [derivationFractionField433_algebraMap]
  change derivationIdealQuotient433 P D hkill (Ideal.Quotient.mk P (X i)) = v i
  rw [derivationIdealQuotient433_mk]
  exact formalDerivationOfVariables433_X v i

theorem formalJacobianKernelDerivation433_X
    (F : J → MvPowerSeries σ k) (hP : P = Ideal.span (Set.range F)) (v : σ → L)
    (hv : ∀ j, (∑ i, algebraMap (MvPowerSeries σ k ⧸ P) L
      (Ideal.Quotient.mk P (pderiv (R := k) i (F j))) * v i) = 0) (i : σ) :
    (formalJacobianKernelDerivation433 P F hP v hv).1
      (algebraMap (MvPowerSeries σ k ⧸ P) L (Ideal.Quotient.mk P (X i))) = v i :=
  (formalJacobianKernelDerivation433 P F hP v hv).2 i

#print axioms formalJacobianKernelDerivation433
#print axioms formalJacobianKernelDerivation433_X

end LiftingCharZero.PadicFixedDeterminant
