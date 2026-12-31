module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import CompactJointTopologicalGenerators
public import FilteredPowerGenerators
public import PrincipalMatrixPowerLayers
public import SquareZeroDetSection
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section


/-! Finite topological generators for the actual level-p² determinant-one
congruence subgroup over the coefficient ring. -/

noncomputable section

namespace LiftingAudit

open Matrix Filter
open scoped Topology

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ)

local notation "w" => (p : R)

abbrev detOnePowerLevel (m : ℕ) :=
  GeneralLinearGroup.map (n := ι) (principalAdicMk w m)

local notation "q" => detOnePowerLevel (ι := ι) p

theorem detOnePowerLevel_reduce {a b : ℕ} (hab : a ≤ b) (g : GL ι R) :
    GeneralLinearGroup.map (principalAdicReduce w hab) (q b g) = q a g := rfl

abbrev deepDetOne : Subgroup (GL ι R) :=
  compactDetOneCongruence (ι := ι) (principalAdicMk w 2)

local notation "H" => deepDetOne (R := R) (ι := ι) p

abbrev deepDetOneLayer (m : ℕ) : Subgroup H := ((q (m + 2)).comp (H).subtype).ker

local notation "L" => deepDetOneLayer (R := R) (ι := ι) p

private theorem powerCoordinates (m : ℕ) (hm : 2 ≤ m) (g : GL ι R) (hg : q m g = 1) :
    ∃ X : Matrix ι ι (PrincipalAdicQuotient w 2),
      q (m + 2) g = principalMatrixExp w m 2 hm (Multiplicative.ofAdd X) := by
  have h := (principalMatrixExp_range w m 2 hm (q (m + 2) g)).mpr
    ((detOnePowerLevel_reduce p (show m ≤ m + 2 by omega) g).trans hg)
  obtain ⟨X, hX⟩ := h
  exact ⟨X.toAdd, hX.symm⟩

private theorem powerLevel_eq_of_first_eq [IsDomain R] (hp : w ≠ 0)
    (m : ℕ) (hm : 2 ≤ m) (x y : GL ι R) (hx : q m x = 1) (hy : q m y = 1)
    (hxy : q (m + 1) x = q (m + 1) y) :
    q (m + 2) (x ^ p) = q (m + 2) (y ^ p) := by
  obtain ⟨X, hX⟩ := powerCoordinates p m hm x hx
  obtain ⟨Y, hY⟩ := powerCoordinates p m hm y hy
  rw [← detOnePowerLevel_reduce p (show m + 1 ≤ m + 2 by omega) x,
    ← detOnePowerLevel_reduce p (show m + 1 ≤ m + 2 by omega) y,
    hX, hY, principalMatrixExp_reduce_to_first, principalMatrixExp_reduce_to_first] at hxy
  have he := principalMatrixExp_injective w m 1 (by omega) hp hxy
  rw [map_pow, map_pow, hX, hY, principalMatrixExp_pow_eq_next, principalMatrixExp_pow_eq_next]
  exact congrArg (principalMatrixExp w (m + 1) 1 (by omega)) he

private theorem powerLevel_next (m : ℕ) (hm : 2 ≤ m) (g : GL ι R) (hg : q m g = 1) :
    q (m + 1) (g ^ p) = 1 := by
  obtain ⟨X, hX⟩ := powerCoordinates p m hm g hg
  rw [← detOnePowerLevel_reduce p (show m + 1 ≤ m + 2 by omega) (g ^ p), map_pow, hX,
    principalMatrixExp_pow_eq_next]
  exact principalMatrixExp_reduces w (m + 1) 1 (by omega) _

variable [IsLocalRing R] [IsDomain R] (hp : (p : R) ≠ 0)
  (hres : (p : R) ∈ IsLocalRing.maximalIdeal R) (i₀ : ι)

include hres in
omit [IsDomain R] in
private theorem powerLevel_reflectsUnits {m : ℕ} (hm : 1 ≤ m) (x : R)
    (hx : IsUnit (principalAdicMk w m x)) : IsUnit x := by
  let f := Ideal.Quotient.factor (show (principalAdicIdeal w) ^ m ≤ IsLocalRing.maximalIdeal R from
    (Ideal.pow_le_self (I := principalAdicIdeal w) (show m ≠ 0 by omega)).trans
      ((Ideal.span_singleton_le_iff_mem _).mpr hres))
  have h := hx.map f
  exact (IsLocalRing.residue_ne_zero_iff_isUnit x).mp (show IsLocalRing.residue R x ≠ 0 from
    h.ne_zero)

include hp hres i₀ in
private theorem powerLevel_lift (m : ℕ) (hm : 2 ≤ m) (g : GL ι R)
    (hg : q (m + 1) g = 1) (hgd : GeneralLinearGroup.det g = 1) :
    ∃ x : GL ι R, q m x = 1 ∧ GeneralLinearGroup.det x = 1 ∧ q (m + 2) g = q (m + 2) (x ^ p) := by
  have h := (principalMatrixExp_range w (m + 1) 1 (by omega) (q (m + 2) g)).mpr
    ((detOnePowerLevel_reduce p (show m + 1 ≤ m + 2 by omega) g).trans hg)
  obtain ⟨Z, hZ⟩ := h
  have hZdet : GeneralLinearGroup.det (principalMatrixExp w (m + 1) 1 (by omega) Z) = 1 := by
    rw [hZ, GeneralLinearGroup.map_det, hgd, map_one]
  have htr : Z.toAdd.trace = 0 :=
    (principalMatrixExp_det_iff w (m + 1) 1 (by omega) hp Z.toAdd).mp hZdet
  let A := principalMatrixExp w m 1 (by omega) Z
  have hA : GeneralLinearGroup.det A = 1 :=
    (principalMatrixExp_det_iff w m 1 (by omega) hp Z.toAdd).mpr htr
  obtain ⟨x, hx, hxd⟩ := exists_linear_lift_with_det_of_reflectsUnits (principalAdicMk w (m + 1))
    Ideal.Quotient.mk_surjective (powerLevel_reflectsUnits p hres (by omega)) i₀ A 1
    (by rw [map_one, hA])
  have hx₀ : q m x = 1 := by
    rw [← detOnePowerLevel_reduce p (show m ≤ m + 1 by omega) x, hx]
    exact principalMatrixExp_reduces w m 1 (by omega) _
  obtain ⟨X, hX⟩ := powerCoordinates p m hm x hx₀
  have hr : principalMatrixExp w m 1 (by omega)
      (Multiplicative.ofAdd ((principalAdicReduce w (show 1 ≤ 2 by omega)).mapMatrix X)) = A := by
    rw [← principalMatrixExp_reduce_to_first p m hm X, ← hX, detOnePowerLevel_reduce]
    exact hx
  have hr' := principalMatrixExp_injective w m 1 (by omega) hp hr
  refine ⟨x, hx₀, hxd, ?_⟩
  rw [map_pow, hX, principalMatrixExp_pow_eq_next, hr']
  exact hZ.symm

variable [TopologicalSpace R] [IsTopologicalRing R] [Finite (PrincipalAdicQuotient (p : R) 3)]

include hp hres i₀ in
theorem deepDetOne_exists_finite_topological_generators
    (hbasis : (𝓝 (1 : H)).HasBasis (fun _ : ℕ => True) fun m => (L m : Set H)) :
    ∃ I : Finset H, (Subgroup.closure (I : Set H)).topologicalClosure = ⊤ := by
  let first := (q 3).comp (H).subtype
  have hdiv (m : ℕ) (x y : H) :
      x / y ∈ L m ↔ q (m + 2) x.val = q (m + 2) y.val := by
    change ((q (m + 2)).comp (H).subtype) (x / y) = 1 ↔ _
    rw [map_div, div_eq_one]
    rfl
  apply exists_finite_topological_generators_of_power_layers L first p hbasis
  · ext g
    exact iff_of_true g.prop.1 (Subgroup.mem_top _)
  · intro g hg
    exact hg
  · intro n g hg
    have hg' : q ((n + 2) + 1) g.val = 1 := hg
    obtain ⟨x, hx, hxd, hEq⟩ := powerLevel_lift p hp hres i₀ (n + 2) (by omega) g.val hg' g.prop.2
    have h2 : q 2 x = 1 := (detOnePowerLevel_reduce p (show 2 ≤ n + 2 by omega) x).symm.trans
      (by rw [hx, map_one])
    let y : H := ⟨x, ⟨h2, hxd⟩⟩
    exact ⟨y, hx, (hdiv (n + 2) g (y ^ p)).mpr hEq⟩
  · intro n x y hx hy hxy
    apply (hdiv (n + 2) (x ^ p) (y ^ p)).mpr
    apply powerLevel_eq_of_first_eq p hp (n + 2) (by omega) x.val y.val hx hy
    exact (hdiv (n + 1) x y).mp hxy
  · intro n x hx
    have h := powerLevel_next p (n + 2) (by omega) x.val hx
    change q (n + 1 + 2) (x.val ^ p) = 1
    exact h

#print axioms detOnePowerLevel_reduce
#print axioms deepDetOne_exists_finite_topological_generators

end LiftingAudit
