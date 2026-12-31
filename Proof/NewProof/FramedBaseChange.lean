module

public import NewProof.FramedGenerators
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Descent through finite free coefficient extensions

A coefficient projection taking one to one extends to series coefficient
by coefficient. It contracts every extended ideal. Together with the
local exchange argument this descends the number of equations through
the actual map of power series rings.
-/
noncomputable section
namespace NewProof.Framed
open IsLocalRing MvPowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

theorem contraction (f : R →+* S) (q : S →+ R) (hq : ∀ a, q (f a) = a)
    (hm : ∀ a b, q (f a * b) = a * q b) (J : Ideal R) :
    Ideal.comap f (J.map f) = J := by
  let K : Ideal S := {
    carrier := {b | ∀ y, q (b*y) ∈ J}
    zero_mem' := fun y => by simp
    add_mem' := by
      intro a b ha hb y
      rw [add_mul,map_add]; exact J.add_mem (ha _) (hb _)
    smul_mem' := by
      intro x a ha y
      rw [smul_eq_mul,mul_comm x,mul_assoc]; exact ha _
  }
  have hk : J.map f ≤ K := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change ∀ y, q (f a * y) ∈ J
    intro y
    rw [hm]
    exact J.mul_mem_right _ ha
  apply le_antisymm _ Ideal.le_comap_map
  intro x hx
  have he : q (f x * 1) ∈ J := hk (Ideal.mem_comap.mp hx) 1
  rwa [mul_one,hq] at he

variable [Algebra R S]

def projectCoeffs (σ : Type*) (q : S →ₗ[R] R) :
    MvPowerSeries σ S →+ MvPowerSeries σ R :=
  AddMonoidHom.mk' (fun f d => q (coeff d f)) (by
    intro A B
    apply MvPowerSeries.ext
    intro d
    change q (coeff d (A+B)) = q (coeff d A) + q (coeff d B)
    rw [map_add,map_add])

theorem projectCoeffs_mul (σ : Type*) (q : S →ₗ[R] R) (A : MvPowerSeries σ R)
    (B : MvPowerSeries σ S) :
    projectCoeffs σ q (MvPowerSeries.map (algebraMap R S) A * B) = A * projectCoeffs σ q B := by
  classical
  apply MvPowerSeries.ext
  intro d
  change q (coeff d (_ * B)) = _
  rw [coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [coeff_map,← Algebra.smul_def,map_smul,smul_eq_mul]
  rfl

theorem projectCoeffs_map (σ : Type*) (q : S →ₗ[R] R) (h : q 1 = 1)
    (A : MvPowerSeries σ R) :
    projectCoeffs σ q (MvPowerSeries.map (algebraMap R S) A) = A := by
  apply MvPowerSeries.ext
  intro d
  change q (coeff d (MvPowerSeries.map (algebraMap R S) A)) = _
  rw [coeff_map,← mul_one (algebraMap R S _),← Algebra.smul_def,map_smul,h,smul_eq_mul,mul_one]

variable [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    [Module.Free R S] [Module.Finite R S]

theorem coefficient_projection : ∃ q : S →ₗ[R] R, q 1 = 1 := by
  classical
  let b := Module.Free.chooseBasis R S
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex R S)
  have h : ∃ i, IsUnit (b.repr 1 i) := by
    by_contra! hn
    have he : (1 : S) ∈ maximalIdeal S := by
      rw [← b.sum_repr 1]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def]
      exact (maximalIdeal S).mul_mem_right _ ((mem_maximalIdeal _).mpr
        (fun hu => hn i (IsLocalHom.map_nonunit (f := algebraMap R S) _ hu)))
    exact (mem_maximalIdeal _).mp he isUnit_one
  obtain ⟨i,hi⟩ := h
  refine ⟨hi.unit⁻¹.val • b.coord i,?_⟩
  change hi.unit⁻¹.val * b.repr 1 i = 1
  exact hi.unit.inv_val

theorem series_contract (σ : Type*) (J : Ideal (MvPowerSeries σ R)) :
    Ideal.comap (MvPowerSeries.map (algebraMap R S)) (J.map (MvPowerSeries.map (algebraMap R S))) = J := by
  obtain ⟨q,hq⟩ := coefficient_projection (R := R) (S := S)
  exact contraction _ (projectCoeffs σ q) (projectCoeffs_map σ q hq) (projectCoeffs_mul σ q) J

variable {σ : Type*}

theorem series_descend [IsLocalRing (MvPowerSeries σ S)] (J : Ideal (MvPowerSeries σ R))
    {c : ℕ} (T : Fin c → MvPowerSeries σ S)
    (h : J.map (MvPowerSeries.map (algebraMap R S)) = Ideal.span (Set.range T)) :
    ∃ F : Fin c → MvPowerSeries σ R, J = Ideal.span (Set.range F) :=
  descend_generators _ (series_contract σ) J T h

#print axioms series_descend
end NewProof.Framed
