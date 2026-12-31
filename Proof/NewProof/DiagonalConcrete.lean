module

public import NewProof.DiagonalLattice
public import NewProof.GradedBasic
public import DiagonalRootGeneration
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Principal-congruence root and diagonal matrices

Here and below the ambient group is any subgroup of GL over an infinite
local domain containing the principal special linear subgroup at t.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix IsLocalRing
open LiftingAudit.RootCongruenceGroups LiftingAudit.DiagonalRootGeneration
open LiftingAudit.DepthControlledDiagonalPair

variable {n R F : Type*} [DecidableEq n] [Fintype n] [CommRing R] [Field F]
  {r : R →+* F} {t : R} {H : Subgroup (GL n R)} {i j : n}

abbrev principalSL (t : R) : Subgroup (GL n R) := Graded.gamma (Ideal.span {t}) 1

abbrev inclusion {S : Type*} [CommRing S] (H : Subgroup (GL n R)) (r : R →+* S) : H →* GL n S :=
  (GeneralLinearGroup.map r).comp H.subtype

theorem inclusion_inj (H : Subgroup (GL n R)) (hr : Function.Injective r) :
    Function.Injective (inclusion H r) := by
  intro a b hab
  apply Subtype.ext
  apply Units.ext
  ext i j
  exact hr (congrArg (fun A : GL n F => A.val i j) hab)

theorem special_mem (A : SpecialLinearGroup n R) :
    SpecialLinearGroup.toGL A ∈ principalSL t ↔
      A ∈ principalCongruence (Ideal.span {t}) := by
  rw [principalSL, Graded.mem_gamma, mem_principalCongruence_iff, Graded.Deep, pow_one]
  have hdet : GeneralLinearGroup.det (SpecialLinearGroup.toGL A) = 1 := Units.ext A.prop
  exact ⟨fun h => h.1, fun h => ⟨h, hdet⟩⟩

theorem principalSL_mono {u : R} (h : t ∣ u) :
    principalSL (n := n) u ≤ principalSL t := by
  intro A hA
  rw [principalSL, Graded.mem_gamma, Graded.Deep, pow_one] at hA ⊢
  exact ⟨fun i j => (Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_span_singleton.mpr h) (hA.1 i j), hA.2⟩

def root (hH : principalSL t ≤ H) (i j : n) (x : R) : H :=
  if h : i ≠ j then
    ⟨SpecialLinearGroup.toGL (SpecialLinearGroup.transvection h (t*x)),
      hH ((special_mem _).mpr (transvection_congruent _ h
        (Ideal.mem_span_singleton.mpr (dvd_mul_right t x))))⟩
  else 1

theorem root_val (hH : principalSL t ≤ H) (hij : i ≠ j) (x : R) :
    (root hH i j x).val.val = transvection i j (t*x) := by
  rw [root, dif_pos hij]; rfl

theorem map_root (hH : principalSL t ≤ H) (hij : i ≠ j) (x : R) :
    (inclusion H r (root hH i j x)).val = transvection i j (r (t*x)) := by
  change (root hH i j x).val.val.map r = _
  rw [root_val hH hij, transvection, Matrix.map_add _ (map_add r), Matrix.map_single,
    Matrix.map_one _ (map_zero r) (map_one r), transvection]

theorem continuous_root [TopologicalSpace R] [IsTopologicalRing R]
    (hH : principalSL t ≤ H) (hij : i ≠ j) :
    Continuous (root hH i j) := by
  have hc {f : R → R} (hf : Continuous f) : Continuous fun x => transvection i j (f x) := by
    apply continuous_matrix
    intro k l
    simp only [transvection, Matrix.add_apply, Matrix.single_apply]
    by_cases he : i = k ∧ j = l
    · simp only [if_pos he]
      exact continuous_const.add hf
    · simp only [if_neg he]
      exact continuous_const
  apply continuous_induced_rng.mpr
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun x : R => (root hH i j x).val.val)
    simp only [root_val hH hij]
    exact hc (continuous_const.mul continuous_id)
  · change Continuous (fun x : R => (root hH i j x).val⁻¹.val)
    have he (x : R) : (root hH i j x).val⁻¹.val = transvection i j (-(t*x)) := by
      rw [root, dif_pos hij]
      change (SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij (t*x)))⁻¹.val = _
      rw [← map_inv, SpecialLinearGroup.transvection_inv]
      rfl
    simp only [he]
    exact hc (continuous_const.mul continuous_id).neg

theorem lift_ratio {a : H} {v : n → F}
    (ha : (inclusion H r a).val = diagonal v) (i j : n) : ∃ s, r s = v i / v j := by
  let A := inclusion H r a
  have hi : r (a.val.val i i) = v i := by
    change A.val i i = _
    rw [show A.val = diagonal v from ha, diagonal_apply_eq]
  have hj : r (a.val⁻¹.val j j) = (v j)⁻¹ := by
    change (inclusion H r a⁻¹).val j j = _
    rw [map_inv]
    have he := congrArg (fun Y : Matrix n n F => Y j j)
      (show A.val * A⁻¹.val = 1 from A.val_inv)
    rw [show A.val = diagonal v from ha, diagonal_mul, one_apply_eq] at he
    exact eq_inv_of_mul_eq_one_right he
  exact ⟨a.val.val i i * a.val⁻¹.val j j, by rw [map_mul, hi, hj, div_eq_mul_inv]⟩

def pair (i j : n) (v : F) (k : n) := if k = i then v else if k = j then v⁻¹ else 1

theorem pair_in (r : R →+* F) (hH : principalSL t ≤ H) (hij : i ≠ j) (u : Rˣ)
    (hu : t ∣ (u : R) - 1) :
    ∃ a : H, (inclusion H r a).val = diagonal (pair i j (r u.val)) := by
  refine ⟨⟨SpecialLinearGroup.toGL (pairSL hij u),
    hH ((special_mem _).mpr (pairSL_congruent _ hij u (Ideal.mem_span_singleton.mpr hu)))⟩, ?_⟩
  change (pairDiagonal i j u).map r = _
  rw [pairDiagonal, Matrix.diagonal_map (map_zero r)]
  apply congrArg diagonal
  funext k
  have he : r u⁻¹.val = (r u.val)⁻¹ :=
    Units.val_inv_eq_inv_val (Units.map r.toMonoidHom u)
  simp only [pair, apply_ite r, he, map_one]

theorem pair_ratio (r : R →+* F) (hH : principalSL t ≤ H) (hij : i ≠ j) (u : Rˣ)
    (hu : t ∣ (u : R) - 1) : Ratio (inclusion H r) i j ((r u.val)^2) := by
  obtain ⟨a, ha⟩ := pair_in r hH hij u hu
  exact ⟨a, _, ha, by simp [pair, hij.symm, div_eq_mul_inv, pow_two]⟩

theorem unit_small [IsLocalRing R] (ht : t ∈ maximalIdeal R) (z : R) :
    IsUnit (1+t*z) := by
  apply isUnit_of_mem_nonunits_one_sub_self
  apply (mem_maximalIdeal _).mp
  rw [show 1-(1+t*z) = -(t*z) by ring]
  exact (maximalIdeal R).neg_mem ((maximalIdeal R).mul_mem_right _ ht)

theorem separating_unit [Infinite R] [IsLocalRing R] (hr : Function.Injective r)
    (ht : t ∈ maximalIdeal R) (ht0 : r t ≠ 0) :
    ∃ u : Rˣ, t ∣ (u : R)-1 ∧ (r u.val)^12 ≠ 1 := by
  have hi : Function.Injective (fun z : R => r (1+t*z)) := by
    intro z w he
    have he' := hr he
    have he'' := congrArg r (add_left_cancel he')
    rw [map_mul, map_mul] at he''
    exact hr (mul_left_cancel₀ ht0 he'')
  have h0 := Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_C_ne_zero (n := 12) (by decide) (1 : F))
  by_contra! h
  apply Set.infinite_range_of_injective hi
  apply h0.subset
  rintro _ ⟨z, rfl⟩
  obtain ⟨u, hu⟩ := unit_small ht z
  have he := h u (by rw [hu, add_sub_cancel_left]; exact dvd_mul_right _ _)
  rw [hu] at he
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, he, sub_self]

end NewProof.Diagonal
