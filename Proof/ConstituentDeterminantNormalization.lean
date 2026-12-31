module

public import PrincipalUnitRoots
public import RegularFrobeniusPrescription
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Int.GCD

@[expose] public section


noncomputable section

open scoped MatrixGroups BigOperators

namespace LiftingCharZero.CHT

open Matrix IsLocalRing RegularFrobenius

variable {R I : Type*} [CommRing R] [IsLocalRing R] [Fintype I] [DecidableEq I]

abbrev residueUnits : Rˣ →* (ResidueField R)ˣ :=
  Units.map (residue R).toMonoidHom

/-- The genuine scalar unit acting on the constituent. -/
def constituentScalar : Rˣ →* GL I R where
  toFun a := diagonalUnit (fun _ => a)
  map_one' := by apply Units.ext; ext i j; simp [diagonalUnit, Matrix.diagonal, Matrix.one_apply]
  map_mul' a b := by
    apply Units.ext
    change Matrix.diagonal (fun _ : I => (a : R)*(b : R)) =
      Matrix.diagonal (fun _ => (a : R))*Matrix.diagonal (fun _ => (b : R))
    rw [Matrix.diagonal_mul_diagonal]

omit [IsLocalRing R] in
theorem constituentScalar_det (a : Rˣ) :
    GeneralLinearGroup.det (constituentScalar (I := I) a) = a^Fintype.card I := by
  apply Units.ext
  change (Matrix.diagonal fun _ : I => (a : R)).det = (a : R)^Fintype.card I
  rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]

omit [IsLocalRing R] in
theorem constituentScalar_commutes (a : Rˣ) (X : GL I R) :
    Commute (constituentScalar a) X := by
  have h : (constituentScalar (I := I) a).val = (a : R) • 1 :=
    (Matrix.smul_one_eq_diagonal (a : R)).symm
  apply Units.ext
  change (constituentScalar a).val*X.val = X.val*(constituentScalar a).val
  rw [h, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

private theorem residue_constituentScalar (a : Rˣ) :
    GeneralLinearGroup.map (residue R) (constituentScalar (I := I) a) =
      constituentScalar (residueUnits (R := R) a) := by
  apply Units.ext
  ext i j
  by_cases h : i = j
  · subst j
    simp [constituentScalar, diagonalUnit, RingHom.mapMatrix_apply, GeneralLinearGroup.map]
  · simp [constituentScalar, diagonalUnit, RingHom.mapMatrix_apply, GeneralLinearGroup.map, h]

/-- With an actual multiplicative section of the residue units,
one can normalize the determinant of an integral intertwiner by a
principal scalar and preserve its exact residue. -/
theorem normalize_constituent_determinant
    [HenselianRing R (maximalIdeal R)] (i : I)
    (S : (ResidueField R)ˣ →* Rˣ) (split : ∀ u, residueUnits (S u) = u)
    (unitDim : IsUnit (Fintype.card I : R)) (A : GL I R) :
    ∃ c : Rˣ, residueUnits c = 1 ∧
      GeneralLinearGroup.det (constituentScalar c*A) = S (residueUnits (GeneralLinearGroup.det A)) ∧
      GeneralLinearGroup.map (residue R) (constituentScalar c*A) =
        GeneralLinearGroup.map (residue R) A := by
  let D := GeneralLinearGroup.det A
  let u := S (residueUnits D)*D⁻¹
  have redU : residueUnits u = 1 := by
    change residueUnits (S (residueUnits D)*D⁻¹) = 1
    rw [map_mul, map_inv, split, mul_inv_cancel]
  obtain ⟨c, redC, powC⟩ := principal_unit_has_pow_root (Fintype.card I)
    (Fintype.card_pos_iff.mpr ⟨i⟩) unitDim u (congrArg Units.val redU)
  have rc : residueUnits c = 1 := Units.ext redC
  refine ⟨c, rc, ?_, ?_⟩
  · rw [map_mul, constituentScalar_det, powC]
    change S (residueUnits D)*D⁻¹*D = _
    rw [inv_mul_cancel_right]
  · rw [map_mul, residue_constituentScalar, rc, map_one, one_mul]

/-- If a power of a unit of degree prime to the residue characteristic
is a distinguished residue lift, the unit itself is a distinguished
residue lift. -/
theorem scalar_in_section_of_pow_in_section
    (S : (ResidueField R)ˣ →* Rˣ) (split : ∀ u, residueUnits (S u) = u)
    (n : ℕ) (hn : IsUnit (n : R)) (a : Rˣ) (hp : a^n ∈ S.range) :
    a = S (residueUnits a) := by
  obtain ⟨x, hx⟩ := hp
  have he : x = residueUnits a ^ n := by
    rw [← map_pow, ← hx, split]
  let b := a*(S (residueUnits a))⁻¹
  have hbR : residueUnits b = 1 := by
    change residueUnits (a*(S (residueUnits a))⁻¹) = 1
    rw [map_mul, map_inv, split, mul_inv_cancel]
  have hb : b^n = 1 := by
    change (a*(S (residueUnits a))⁻¹)^n = 1
    rw [mul_pow, inv_pow, ← map_pow, ← he, hx, mul_inv_cancel]
  have hone : b = 1 :=
    Units.ext (principal_unit_pow_eq_one n hn (b : R) (congrArg Units.val hbR) (congrArg Units.val hb))
  exact mul_inv_eq_one.mp hone

variable {Γ : Type*} [Group Γ]

/-- First normalize the determinant by a principal scalar, then
choose the unique residue-unit correction making the intertwiner
have the prescribed prime-power exponent. -/
theorem normalize_constituent_inertia
    [HenselianRing R (maximalIdeal R)] (i : I)
    (S : (ResidueField R)ˣ →* Rˣ) (split : ∀ u, residueUnits (S u) = u)
    (unitDim : IsUnit (Fintype.card I : R))
    (ρ : Γ →* GL I R) (s : MulAut Γ) (A : GL I R)
    (action : ∀ g, A*ρ g*A⁻¹ = ρ (s g))
    (m : ℕ) (order : s^m = 1) (prime : (Nat.card (ResidueField R)ˣ).Coprime m)
    (scalar : ∀ X : GL I R, (∀ g, Commute X (ρ g)) → ∃ a : Rˣ, X = constituentScalar a) :
    ∃ B : GL I R, (∀ g, B*ρ g*B⁻¹ = ρ (s g)) ∧ B^m = 1 ∧ GeneralLinearGroup.det B = 1 := by
  obtain ⟨c, _, hd, _⟩ := normalize_constituent_determinant i S split unitDim A
  let C := constituentScalar (I := I) c*A
  have scalar_conj (a : Rˣ) (M X : GL I R) :
      (constituentScalar a*M)*X*(constituentScalar a*M)⁻¹ = M*X*M⁻¹ := by
    calc
      _ = constituentScalar a*(M*X*M⁻¹)*(constituentScalar a)⁻¹ := by group
      _ = _ := by rw [(constituentScalar_commutes a (M*X*M⁻¹)).eq, mul_inv_cancel_right]
  have hC (g : Γ) : C*ρ g*C⁻¹ = ρ (s g) := by
    change (constituentScalar c*A)*ρ g*(constituentScalar c*A)⁻¹ = _
    rw [scalar_conj, action]
  have hCp (j : ℕ) (g : Γ) : C^j*ρ g*(C^j)⁻¹ = ρ ((s^j) g) := by
    induction j generalizing g with
    | zero => simp
    | succ j ih =>
      calc
        _ = C^j*(C*ρ g*C⁻¹)*(C^j)⁻¹ := by rw [pow_succ]; group
        _ = ρ ((s^j) (s g)) := by rw [hC, ih]
        _ = _ := by rw [pow_succ]; rfl
  have cm (g : Γ) : Commute (C^m) (ρ g) := by
    apply mul_inv_eq_iff_eq_mul.mp
    simpa only [order, MulAut.one_apply] using hCp m g
  obtain ⟨a, ha⟩ := scalar (C^m) cm
  have a_det : a^Fintype.card I ∈ S.range := by
    rw [← constituentScalar_det (I := I), ← ha, map_pow]
    exact S.range.pow_mem ⟨_, hd.symm⟩ m
  have haS := scalar_in_section_of_pow_in_section S split _ unitDim a a_det
  have bij : Function.Bijective (fun x : (ResidueField R)ˣ => x^m) :=
    Nat.Coprime.pow_left_bijective prime
  obtain ⟨b, hb⟩ := bij.2 (residueUnits a)⁻¹
  change b^m = (residueUnits a)⁻¹ at hb
  let B := constituentScalar (I := I) (S b)*C
  have exp : B^m = 1 := by
    change (constituentScalar (S b)*C)^m = 1
    rw [(constituentScalar_commutes (S b) C).mul_pow, ha, ← map_pow, ← map_pow, hb,
      map_inv, ← haS, ← map_mul, inv_mul_cancel, map_one]
  have hdB : GeneralLinearGroup.det B ∈ S.range := by
    change GeneralLinearGroup.det (constituentScalar (S b)*C) ∈ _
    rw [map_mul, constituentScalar_det]
    exact S.range.mul_mem (S.range.pow_mem ⟨b, rfl⟩ _) ⟨_, hd.symm⟩
  obtain ⟨q, hq⟩ := hdB
  have powDet : (GeneralLinearGroup.det B)^m = 1 := by rw [← map_pow, exp, map_one]
  have qPow : q^m = 1 := by
    have eq := congrArg residueUnits powDet
    rw [← hq, ← map_pow, split, map_one] at eq
    exact eq
  have qOne : q = 1 := bij.1 (show q^m = (1 : (ResidueField R)ˣ)^m by rw [qPow, one_pow])
  refine ⟨B, ?_, exp, by rw [← hq, qOne, map_one]⟩
  intro g
  change (constituentScalar (S b)*C)*ρ g*(constituentScalar (S b)*C)⁻¹ = _
  rw [scalar_conj, hC]

#print axioms normalize_constituent_determinant
#print axioms scalar_in_section_of_pow_in_section
#print axioms normalize_constituent_inertia

end LiftingCharZero.CHT
