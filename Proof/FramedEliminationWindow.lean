module

public import NativeEliminationWindowStationarity
public import RegularEliminationParameters
public import ElementaryRootConjugation

@[expose] public section


noncomputable section

open scoped MatrixGroups

namespace LiftingAudit.FramedEliminationWindow

open Matrix RegularFrobenius IntegralWindowAlgebra NativeEliminationWindow
open ElementaryRootConjugation RegularEliminationParameters

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
variable {π : R} {m d s q : ℕ} {i j : I}
variable {frame : SpecialLinearGroup I R} {Xred : GL I (DVRMod π m)}

local notation "P" => SpecialLinearGroup.toGL frame

/-- Transport an actual relative matrix through the same frame used by
    the seed and root tests. The correction is conjugated integrally. -/
theorem transport_relative (A r : ℕ) (V : GL I R) (C : Matrix I I R)
    (h : matRed π (A+r) V.val = matRed π (A+r) (1+π^A • C)) :
    matRed π (A+r) (MulAut.conj P V).val =
      matRed π (A+r) (1+π^A • conjugateMatrix frame C) := by
  change matRed π (A+r) ((P : GL I R).val * V.val * (P⁻¹ : GL I R).val) = _
  rw [map_mul, map_mul, h, ← map_mul, ← map_mul, mul_add, add_mul, mul_one, Units.mul_inv]
  congr 2
  rw [Matrix.mul_smul, smul_mul_assoc]
  rfl

/-- The stationary regular-root family formed from the diagonal of the
    selected-prime norm replacement. The small moving frame lies
    inside the original special-linear frame. -/
abbrev Family (b : Parameters π m d s i j q frame Xred) (hij : i ≠ j) :=
  IntegralEliminationMember π s i j hij q b.diagonal

abbrev frobenius (b : Parameters π m d s i j q frame Xred) {hij : i ≠ j}
    (x : Family b hij) : GL I R := MulAut.conj P x.frobenius

abbrev inertia (b : Parameters π m d s i j q frame Xred) {hij : i ≠ j}
    (x : Family b hij) : GL I R := MulAut.conj P x.inertia

/-- The actual local seed has the selected Frobenius lift and trivial
    inertia. The framed root used in later corrections is the one used
    by the primal and dual tests. -/
theorem actual_seed (b : Parameters π m d s i j q frame Xred) (hij : i ≠ j) :
    ∃ x : Family b hij, frobenius b x = b.frobenius ∧ inertia b x = 1 := by
  let x := IntegralEliminationMember.seed π s i j hij q b.diagonal b.root_ratio
  refine ⟨x, ?_, ?_⟩
  · simpa [frobenius, IntegralEliminationMember.frobenius, x,
      IntegralEliminationMember.seed, MulAut.conj_apply, framedDiagonal] using b.frobenius_eq.symm
  · suffices hx : x.inertia = 1 by rw [inertia, hx, map_one]
    change (1 : GL I R) * rootUnit i j hij (π^(3*s)*0) * (1 : GL I R)⁻¹ = 1
    rw [one_mul, inv_one, mul_one, mul_zero]
    apply Units.ext
    simp [rootUnit_val]

/-- Every member has the exact tame relation at the actual local
    residue cardinality, in the original global frame. -/
theorem tame (b : Parameters π m d s i j q frame Xred) {hij : i ≠ j}
    (x : Family b hij) :
    frobenius b x * inertia b x * (frobenius b x)⁻¹ = (inertia b x)^q := by
  simpa only [frobenius, inertia, map_mul, map_inv, map_pow] using
    congrArg (MulAut.conj P) x.tame

/-- The full stationary integral regular-root window, at the selected
    prime's exact norm and in the original global root frame. -/
theorem actual_window [IsLocalRing R] (b : Parameters π m d s i j q frame Xred) {hij : i ≠ j}
    (x : Family b hij) (hπ : Irreducible π) {r A : ℕ}
    (hr : 0 < r) (hrs : r ≤ s) (hA : 3*s ≤ A)
    (C : Matrix I I R) (hC : C.trace = 0)
    (hdiag : (∀ k, C k k = 0) ∨ (C i i = C j j ∧ ∃ k, i ≠ k ∧ j ≠ k))
    (c : R) :
    ∃ y : Family b hij,
      GeneralLinearGroup.det (frobenius b y) = GeneralLinearGroup.det (frobenius b x) ∧
      GeneralLinearGroup.det (inertia b y) = GeneralLinearGroup.det (inertia b x) ∧
      matRed π (A+r) (frobenius b y * (frobenius b x)⁻¹).val =
        matRed π (A+r) (1 + π^A • conjugateMatrix frame C) ∧
      matRed π (A+r) (inertia b y * (inertia b x)⁻¹).val =
        matRed π (A+r) (1 + π^A • (c • conjugateMatrix frame (Matrix.single i j 1))) := by
  have hmax : π ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hπ.not_isUnit
  obtain ⟨y, hDX, hDY, hX, hY⟩ := x.stationary_window hmax hr hrs hA
    b.slope b.unit_gap C hC hdiag c
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · simpa only [frobenius, MulAut.conj_apply, map_mul, map_inv] using
      congrArg (MulAut.conj (GeneralLinearGroup.det P)) hDX
  · simpa only [inertia, MulAut.conj_apply, map_mul, map_inv] using
      congrArg (MulAut.conj (GeneralLinearGroup.det P)) hDY
  · simpa only [frobenius, map_mul, map_inv] using
      transport_relative (frame := frame) A r _ _ hX
  · simpa only [inertia, map_mul, map_inv, conjugate_smul, rootMatrix] using
      transport_relative (frame := frame) A r _ _ hY

#print axioms transport_relative
#print axioms actual_seed
#print axioms tame
#print axioms actual_window

end LiftingAudit.FramedEliminationWindow
