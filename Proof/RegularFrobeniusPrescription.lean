module

public import RegularFrobeniusJet
public import Mathlib.Tactic

@[expose] public section


namespace RegularFrobenius

open scoped BigOperators MatrixGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

open Matrix

/-- A diagonal in the actual matrix unit group. -/
def diagonalUnit (t : ι → Rˣ) : GL ι R where
  val := diagonal (fun i => (t i : R))
  inv := diagonal (fun i => ((t i)⁻¹ : Rˣ).val)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Units.mul_inv, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp only [Units.inv_mul, Matrix.diagonal_one]

/-- Conjugation by the integral root frame. -/
def framedDiagonal (t : ι → Rˣ) (P : GL ι R) : GL ι R := P * diagonalUnit t * P⁻¹

theorem cast_det_framed (P : GL ι R) (t : ι → Rˣ) :
    (Matrix.GeneralLinearGroup.det (framedDiagonal t P) : R) = ∏ i, (t i : R) := by
  have hD : (Matrix.GeneralLinearGroup.det (diagonalUnit t) : R) = ∏ i, (t i : R) :=
    Matrix.det_diagonal
  have hdet : Matrix.GeneralLinearGroup.det (framedDiagonal t P) =
      Matrix.GeneralLinearGroup.det (diagonalUnit t) := by
    simp [framedDiagonal, mul_assoc]
  rw [hdet, hD]

theorem map_framed_diagonal (f : R →+* S) (P : GL ι R) {t t' : ι → Rˣ}
    (h : ∀ i, f (t i : R) = f (t' i : R)) :
    Matrix.GeneralLinearGroup.map f (framedDiagonal t P) =
      Matrix.GeneralLinearGroup.map f (framedDiagonal t' P) := by
  change (Matrix.GeneralLinearGroup.map f) (P * diagonalUnit t * P⁻¹) =
    (Matrix.GeneralLinearGroup.map f) (P * diagonalUnit t' * P⁻¹)
  simp only [map_mul, map_inv]
  congr 2
  apply Units.ext
  change f.mapMatrix (diagonal (fun i => (t i : R))) =
    f.mapMatrix (diagonal (fun i => (t' i : R)))
  ext i j
  by_cases h₀ : i = j
  · subst j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply, h]
  · simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_ne _ h₀]

theorem map_framed_diagonal_eq_one (f : R →+* S) (P : GL ι R) (t : ι → Rˣ)
    (h : ∀ i, f (t i : R) = 1) :
    Matrix.GeneralLinearGroup.map f (framedDiagonal t P) = 1 := by
  have hh := map_framed_diagonal f P (t := t) (t' := fun _ => 1) (by simpa using h)
  rw [hh]
  have hD : diagonalUnit (fun _ : ι => (1 : Rˣ)) = 1 := by
    apply Units.ext
    exact Matrix.diagonal_one
  simp [framedDiagonal, hD]

/-- Principal determinant-one subgroup of a reduced matrix group. -/
def principalSL (residue : S →+* T) : Subgroup (GL ι S) :=
  (Matrix.GeneralLinearGroup.det (n := ι) (R := S)).ker ⊓
    (Matrix.GeneralLinearGroup.map residue).ker

/-- An actual framed diagonal with determinant one and trivial residue lies in the
precise principal determinant-one subgroup used in the joint image. -/
theorem framed_diagonal_principal (f : R →+* S) (residue : S →+* T) (P : GL ι R) (t : ι → Rˣ)
    (hdet : (∏ i, t i) = 1) (hres : ∀ i, (residue.comp f) (t i : R) = 1) :
    Matrix.GeneralLinearGroup.map f (framedDiagonal t P) ∈ principalSL residue := by
  constructor
  · apply Units.ext
    change (f.mapMatrix (framedDiagonal t P : Matrix ι ι R)).det = 1
    rw [← RingHom.map_det]
    change f (Matrix.GeneralLinearGroup.det (framedDiagonal t P) : R) = 1
    rw [cast_det_framed]
    change f (∏ i, Units.coeHom R (t i)) = 1
    rw [← map_prod, hdet, map_one, map_one]
  · change Matrix.GeneralLinearGroup.map residue
      (Matrix.GeneralLinearGroup.map f (framedDiagonal t P)) = 1
    rw [← MonoidHom.comp_apply, ← Matrix.GeneralLinearGroup.map_comp]
    exact map_framed_diagonal_eq_one _ _ _ hres

/-- After prescribing the starting diagonal, a prime of the chosen framed type
has a matrix lift with the exact root ratio at its actual norm. This uses only
the full principal kernel and framed Chebotarev as existence inputs. -/
theorem framed_prescription_lifts {G C Primes : Type*} [Group G] [Group C]
    (matrix : G →* GL ι S) (external : G →* C)
    (f : R →+* S) (residue : S →+* T)
    (hprincipal : ∀ x ∈ principalSL residue, ∃ g, external g = 1 ∧ matrix g = x)
    (y : C) (hy : ∃ g, external g = y ∧ matrix g ∈ principalSL residue)
    (i j : ι) (P : GL ι R) (t₀ : ι → Rˣ)
    (hdet₀ : (∏ i, t₀ i) = 1) (hres₀ : ∀ i, (residue.comp f) (t₀ i : R) = 1)
    (frobenius : Primes → G → Prop) (chebotarev : ∀ g, ∃ v, frobenius v g)
    (norm : Primes → R)
    (actual : ∀ v g, frobenius v g → external g = y →
      ∃ t : ι → Rˣ, (∏ i, t i) = 1 ∧
        (t i : R) = norm v * (t j : R) ∧ (∀ k, f (t₀ k : R) = f (t k : R))) :
    ∃ (v : Primes) (g : G) (X : GL ι R), frobenius v g ∧ external g = y ∧
      matrix g = Matrix.GeneralLinearGroup.map f (framedDiagonal t₀ P) ∧
      Matrix.GeneralLinearGroup.map f X = matrix g ∧ Matrix.GeneralLinearGroup.det X = 1 ∧
      let N := (P : Matrix ι ι R) * single i j 1 * ((P⁻¹ : GL ι R) : Matrix ι ι R)
      (X : Matrix ι ι R) * N = (norm v • N) * (X : Matrix ι ι R) := by
  let X₀ := Matrix.GeneralLinearGroup.map f (framedDiagonal t₀ P)
  have hX₀ : X₀ ∈ principalSL residue := framed_diagonal_principal f residue P t₀ hdet₀ hres₀
  obtain ⟨v, g, hfrob, hge, hgm⟩ := framed_frobenius_with_coordinates
    matrix external (principalSL residue) hprincipal hX₀ hy chebotarev
  obtain ⟨t, ht, hratio, hred⟩ := actual v g hfrob hge
  refine ⟨v, g, framedDiagonal t P, hfrob, hge, hgm, ?_, ?_, ?_⟩
  · rw [hgm]
    exact (map_framed_diagonal f P hred).symm
  · apply Units.ext
    rw [cast_det_framed]
    change (∏ i, Units.coeHom R (t i)) = 1
    rw [← map_prod, ht, map_one]
  · exact conjugate_diagonal_mul_root i j (fun k => (t k : R)) (norm v) hratio P

#print axioms framed_prescription_lifts

end RegularFrobenius
