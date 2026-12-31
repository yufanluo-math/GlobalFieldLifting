module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section


noncomputable section

namespace LiftingCharZero.PadicFixedDeterminant

open Matrix IsLocalRing

variable {A k ι : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
  [Field k] [Finite k] [Fintype ι] [DecidableEq ι]

private theorem artin_maximalIdeal_nilpotent433 :
    IsNilpotent (maximalIdeal A) := by
  rw [← ringJacobson_eq_maximalIdeal, ← Ideal.jacobson_bot]
  exact IsArtinianRing.isNilpotent_jacobson_bot

/-- An Artin target with the specified finite residue field is finite.
The residue map remains the one in the original framed problem. -/
theorem finite_artinFramedTarget433 (r : A →+* k)
    (hker : RingHom.ker r = maximalIdeal A) (hsur : Function.Surjective r) :
    Finite A := by
  let e : (A ⧸ maximalIdeal A) ≃+* k := hker ▸ (r.quotientKerEquivOfSurjective hsur)
  let : Finite (ResidueField A) := Finite.of_equiv k e.symm.toEquiv
  obtain ⟨N, hN⟩ := artin_maximalIdeal_nilpotent433 (A := A)
  let : Finite (A ⧸ (⊥ : Ideal A)) :=
    finite_quotient_iff.mpr ⟨N, le_of_eq (hN.trans Ideal.zero_eq_bot)⟩
  exact Finite.of_equiv _ (RingEquiv.quotientBot A).toEquiv

/-- For every Artin target in the literal framed functor the congruence
kernel of its actual residue map on invertible matrices is a finite
p-group, even when its maximal ideal is not principal. -/
theorem artinFramedResidualKernel_isPGroup433 (p : ℕ) [Fact p.Prime] [CharP k p]
    (r : A →+* k) (hker : RingHom.ker r = maximalIdeal A)
    (hsur : Function.Surjective r) :
    IsPGroup p (GeneralLinearGroup.map (n := ι) r).ker := by
  classical
  let : Finite A := finite_artinFramedTarget433 r hker hsur
  let K := (GeneralLinearGroup.map (n := ι) r).ker
  have e : K ≃ (ι → ι → maximalIdeal A) := {
    toFun := fun g i j => ⟨(g.val : Matrix ι ι A) i j - (1 : Matrix ι ι A) i j, by
      rw [← hker, RingHom.mem_ker, map_sub, sub_eq_zero]
      have hg := (GeneralLinearGroup.ext_iff _ _).mp g.property i j
      change r ((g.val : Matrix ι ι A) i j) = (1 : Matrix ι ι k) i j at hg
      rw [hg, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp⟩
    invFun := fun X => by
      let U : Matrix ι ι A := 1 + Matrix.of (fun i j => (X i j).val)
      have hU : U.map r = 1 := by
        ext i j
        have hX : r (X i j).val = 0 := RingHom.mem_ker.mp (hker.symm ▸ (X i j).property)
        change r ((1 : Matrix ι ι A) i j + (X i j).val) = (1 : Matrix ι ι k) i j
        rw [map_add, hX, add_zero, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have hdet : r U.det = 1 := by
        rw [r.map_det]
        change (U.map r).det = 1
        rw [hU, det_one]
      have hu : IsUnit U.det := by
        by_contra hn
        have hm : U.det ∈ maximalIdeal A := (mem_maximalIdeal _).mpr hn
        have hz := RingHom.mem_ker.mp (hker.symm ▸ hm)
        exact one_ne_zero (hdet.symm.trans hz)
      exact ⟨GeneralLinearGroup.mk'' U hu, Units.ext hU⟩
    left_inv := fun g => by
      apply Subtype.ext
      apply GeneralLinearGroup.ext
      intro i j
      change (1 : Matrix ι ι A) i j + ((g.val : Matrix ι ι A) i j - _) = _
      abel
    right_inv := fun X => by
      funext i j
      apply Subtype.ext
      change (1 : Matrix ι ι A) i j + (X i j).val - _ = _
      abel
  }
  obtain ⟨N, hN⟩ := artin_maximalIdeal_nilpotent433 (A := A)
  have hp : (p : A) ∈ maximalIdeal A := by
    rw [← hker, RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hzero : (p : A) ^ N = 0 := by
    have hpow := Ideal.pow_mem_pow hp N
    rw [hN, Ideal.zero_eq_bot] at hpow
    exact Ideal.mem_bot.mp hpow
  have hFun : IsPGroup p (Multiplicative (ι → ι → maximalIdeal A)) := by
    intro X
    refine ⟨N, Multiplicative.toAdd.injective ?_⟩
    funext i j
    apply Subtype.ext
    change (p ^ N : ℕ) • (X.toAdd i j).val = 0
    rw [nsmul_eq_mul, Nat.cast_pow, hzero, zero_mul]
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hFun
  exact IsPGroup.of_card ((Nat.card_congr e).trans hn)

#print axioms finite_artinFramedTarget433
#print axioms artinFramedResidualKernel_isPGroup433

end LiftingCharZero.PadicFixedDeterminant
