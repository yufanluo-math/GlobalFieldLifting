module

public import NewProof.LocalAverage
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Existence of the integral lift over the original complete local ring
whenever the order of a finite group is invertible. Its determinant is
automatically the Teichmüller lift, by prime-to-p torsion injectivity. -/
noncomputable section
namespace NewProof.Local
open Matrix Graded IsLocalRing Selmer
variable {Γ R ι : Type} [Group Γ] [Fintype Γ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {c : R} {I : Ideal R} {a : ℕ}

omit [Fintype Γ] in
theorem Approx.project {A : Γ → GL ι R} (h : Approx I a A) (g k : Γ) :
    GeneralLinearGroup.map (proj I a) (A (g*k)) =
      GeneralLinearGroup.map (proj I a) (A g) * GeneralLinearGroup.map (proj I a) (A k) := by
  rw [← map_mul]
  exact Units.ext (Matrix.ext fun i j => Ideal.Quotient.eq.mpr (h g k i j))

variable [IsLocalRing R]
local notation "M" => maximalIdeal R

omit [Fintype Γ] in
theorem approx_first {A : Γ → GL ι R} {P : Γ →* GL ι (ResidueField R)}
    (ha : ∀ g, GeneralLinearGroup.map (residue R) (A g) = P g) :
    Approx M 1 A := by
  intro g k
  apply res_matrix_eq.mp
  rw [← Units.val_mul]
  exact congrArg Units.val ((ha (g*k)).trans ((map_mul P g k).trans
    ((congrArg₂ (·*·) (ha g).symm (ha k).symm).trans (map_mul _ _ _).symm)))

theorem approximate_tower (hc : c * (Fintype.card Γ:R) = 1) (P : Γ →* GL ι (ResidueField R)) :
    ∃ A : ℕ → Γ → GL ι R, (∀ g, GeneralLinearGroup.map (residue R) (A 0 g) = P g) ∧
      (∀ n, Approx M (n+1) (A n)) ∧
      ∀ n g, Deep M (n+1) ((A (n+1) g).val-(A n g).val) := by
  choose X hX using fun g => lift_matrix (P g)
  let Jet := fun n => { A : Γ → GL ι R // Approx M (n+1) A }
  have hstep (n : ℕ) (Y : Jet n) :
      ∃ Z : Jet (n+1), ∀ g, Deep M (n+1) ((Z.val g).val-(Y.val g).val) := by
    obtain ⟨Z,hz,hc'⟩ := Y.property.step (by omega) hc
    exact ⟨⟨Z,hz⟩,hc'⟩
  choose next hn using hstep
  let A (n : ℕ) : Jet n := Nat.rec (motive:=Jet) ⟨X,approx_first hX⟩ next n
  exact ⟨fun n => (A n).val,hX,fun n => (A n).property,fun n => hn n (A n)⟩

variable [IsAdicComplete (maximalIdeal R) R]

theorem prime_to_p_lift (hc : c * (Fintype.card Γ:R) = 1)
    (P : Γ →* GL ι (ResidueField R)) :
    ∃ U : Γ →* GL ι R, ∀ g, GeneralLinearGroup.map (residue R) (U g) = P g := by
  obtain ⟨A,hA,ha,hs⟩ := approximate_tower hc P
  have he {m n : ℕ} (hmn : m ≤ n) (g : Γ) :
      GeneralLinearGroup.map (proj M m) (A n g) = GeneralLinearGroup.map (proj M m) (A m g) := by
    induction n,hmn using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      apply Eq.trans _ ih
      exact Units.ext (Matrix.ext fun i j => Ideal.Quotient.eq.mpr
        ((hs n g).weaken (by omega : m ≤ n+1) i j))
  have hproj (n) : Approx M n (A n) := fun g k => (ha n g k).weaken (Nat.le_succ n)
  let ρ (n : ℕ) := MonoidHom.mk' (fun g => GeneralLinearGroup.map (proj M n) (A n g))
    (hproj n).project
  have hcomp {m n} (h : m ≤ n) (g) :
      GeneralLinearGroup.map (Ideal.Quotient.factorPow M h) (ρ n g) = ρ m g := he h g
  let U := adicRepresentation M ρ hcomp
  refine ⟨U,fun g => ?_⟩
  have eq₁ : GeneralLinearGroup.map (proj M 1) (U g) =
      GeneralLinearGroup.map (proj M 1) (A 1 g) := adicRepresentation_reduce M ρ hcomp g 1
  have h₁ : GeneralLinearGroup.map (residue R) (U g) =
      GeneralLinearGroup.map (residue R) (A 1 g) :=
    congrArg (GeneralLinearGroup.map (res M le_rfl)) eq₁
  exact h₁.trans ((Units.ext (res_matrix_eq.mpr (hs 0 g))).trans (hA g))

omit [IsAdicComplete (maximalIdeal R) R] in
theorem torsion_unique {x y : Rˣ} {m : ℕ} (hm : IsUnit (m:R))
    (he : residue R x.val = residue R y.val) (hx : x^m = 1) (hy : y^m = 1) : x = y := by
  have h : IsUnit (∑ i ∈ Finset.range m, x.val^i*y.val^(m-1-i)) := by
    rw [← residue_ne_zero_iff_isUnit,map_sum]
    simp only [map_mul,map_pow,he,geom_sum₂_self]
    have hn := (residue_ne_zero_iff_isUnit _).mpr hm
    rw [map_natCast] at hn
    exact mul_ne_zero hn (pow_ne_zero _ ((residue_ne_zero_iff_isUnit _).mpr y.isUnit))
  have h₁ : x.val^m = 1 := congrArg Units.val hx
  have h₂ : y.val^m = 1 := congrArg Units.val hy
  have he' := geom_sum₂_mul x.val y.val m
  rw [h₁,h₂,sub_self] at he'
  exact Units.ext (sub_eq_zero.mp (h.mul_right_eq_zero.mp he'))

theorem prime_to_p_teich (hc : c * (Fintype.card Γ:R) = 1)
    (t : (ResidueField R)ˣ →* Rˣ) (ht : ∀ x, residue R (t x).val = x.val)
    (P : Γ →* GL ι (ResidueField R)) :
    ∃ U : Γ →* GL ι R, ∀ g, GeneralLinearGroup.map (residue R) (U g) = P g ∧
      GeneralLinearGroup.det (U g) = t (GeneralLinearGroup.det (P g)) := by
  obtain ⟨U,hU⟩ := prime_to_p_lift hc P
  refine ⟨U,fun g => ⟨hU g,?_⟩⟩
  have hm : IsUnit (Fintype.card Γ:R) := ⟨⟨_,c,by rwa [mul_comm],hc⟩,rfl⟩
  apply torsion_unique hm
  · rw [ht,← hU g,GeneralLinearGroup.map_det]; rfl
  · rw [← map_pow,← map_pow,pow_card_eq_one,map_one,map_one]
  · rw [← map_pow,← map_pow,← map_pow,pow_card_eq_one,map_one,map_one,map_one]

end NewProof.Local
