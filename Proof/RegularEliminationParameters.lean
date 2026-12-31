module

public import RegularFrobeniusDVRDepth
public import RegularStationaryNorm

@[expose] public section


noncomputable section

open scoped MatrixGroups Padic ENat

namespace LiftingAudit.RegularEliminationParameters

open Matrix RegularFrobenius RegularStationaryNorm
open IsDedekindDomain IsDiscreteValuationRing

variable {R I : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- Exact valuation of every eigenvalue gap gives the unit slopes required
    by the integral Frobenius correction, in the same root frame. -/
theorem exists_unit_gap_slopes {π : R} (hπ : Irreducible π) {s : ℕ} (t : I → Rˣ)
    (hgaps : ∀ k l, k ≠ l → addVal R ((t k : R) - (t l : R)) = s) :
    ∃ u : I → I → Rˣ, ∀ k l, k ≠ l →
      (t k : R) - (t l : R) = π^s * (u k l : R) * (t l : R) := by
  classical
  have ex (k l : I) (hkl : k ≠ l) :
      ∃ u : Rˣ, (t k : R) - (t l : R) = π^s * (u : R) * (t l : R) := by
    have hv := hgaps k l hkl
    have hz : (t k : R) - (t l : R) ≠ 0 := by
      intro h
      rw [h, addVal_zero] at hv
      exact ENat.top_ne_natCast s hv
    obtain ⟨n, a, ha⟩ := eq_unit_mul_pow_irreducible hz hπ
    have hs : n = s := ENat.natCast_inj.mp ((addVal_def _ a hπ n ha).symm.trans hv)
    refine ⟨a * (t l)⁻¹, ?_⟩
    have hcancel : ((a * (t l)⁻¹ : Rˣ) : R) * (t l : R) = (a : R) := by
      simpa only [Units.val_mul] using
        congrArg (fun b : Rˣ => (b : R))
          (show (a * (t l)⁻¹) * t l = a by rw [mul_assoc, inv_mul_cancel, mul_one])
    rw [mul_assoc, hcancel, mul_comm (π^s), ← hs]
    exact ha
  choose slope hslope using ex
  refine ⟨fun k l => if hkl : k ≠ l then slope k l hkl else 1, ?_⟩
  intro k l hkl
  simpa only [dif_pos hkl] using hslope k l hkl

/-- The arithmetic input to the elimination window at the selected prime.
    The matrix, frame, determinant, seed precision and stationary precision
    all refer to the actual norm replacement. -/
structure Parameters (π : R) (m short gap : ℕ) (i j : I) (N : ℕ)
    (frame : SpecialLinearGroup I R) (seed : GL I (DVRMod π m)) where
  diagonal : I → Rˣ
  frobenius : GL I R
  frobenius_eq : frobenius = framedDiagonal diagonal (SpecialLinearGroup.toGL frame)
  seed_eq : GeneralLinearGroup.map (dvrReduce π m) frobenius = seed
  stationary : GeneralLinearGroup.map (dvrReduce π short) frobenius = 1
  determinant : GeneralLinearGroup.det frobenius = 1
  root_ratio : (diagonal i : R) = (N : R) * (diagonal j : R)
  slope : I → I → Rˣ
  unit_gap : ∀ k l, k ≠ l →
    (diagonal k : R) - (diagonal l : R) = π^gap * (slope k l : R) * (diagonal l : R)
  norm_stationary : π ^ short ∣ (N : R) - 1

/-- Transport the exact arithmetic norm to the natural-number exponent in
    the tame relation. A supplied residue-field equivalence identifies the
    norm with the finite cardinality in the local model. -/
theorem from_norm_replacement {p : ℕ} [Fact p.Prime] (ιp : ℤ_[p] →+* R)
    {π : R} (hπ : Irreducible π) {m short gap : ℕ} (i j : I)
    {κ κlocal : Type*} [Fintype κlocal] (same_residue : κlocal ≃ κ)
    (frame : SpecialLinearGroup I R) (seed : GL I (DVRMod π m))
    (replacement : ∃ N : ℤ_[p]ˣ, (N : ℤ_[p]) = Nat.card κ ∧
      ∃ (t : I → Rˣ) (X : GL I R), X = framedDiagonal t (SpecialLinearGroup.toGL frame) ∧
        GeneralLinearGroup.map (dvrReduce π m) X = seed ∧
        GeneralLinearGroup.map (dvrReduce π short) X = 1 ∧
        GeneralLinearGroup.det X = 1 ∧
        (t i : R) = ιp (N : ℤ_[p]) * (t j : R) ∧
        ∀ k l, k ≠ l → addVal R ((t k : R) - (t l : R)) = gap) :
    Nonempty (Parameters π m short gap i j (Fintype.card κlocal) frame seed) := by
  obtain ⟨N, hN, t, X, hX, hseed, hstat, hdet, hratio, hgaps⟩ := replacement
  have hcard : Nat.card κ = Fintype.card κlocal :=
    (Nat.card_congr same_residue).symm.trans Nat.card_eq_fintype_card
  rw [hN, hcard, map_natCast] at hratio
  obtain ⟨u, hu⟩ := exists_unit_gap_slopes hπ t hgaps
  have hnorm : π ^ short ∣ (Fintype.card κlocal : R) - 1 := by
    apply stationary_framed_norm_divisibility π short _ t hratio
    exact hX ▸ hstat
  exact ⟨⟨t, X, hX, hseed, hstat, hdet, hratio, u, hu, hnorm⟩⟩

#print axioms exists_unit_gap_slopes
#print axioms from_norm_replacement

end LiftingAudit.RegularEliminationParameters
