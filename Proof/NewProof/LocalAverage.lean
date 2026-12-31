module

public import NewProof.LocalPairs
public import NewProof.MixedHeights
public import NewProof.SelmerAdic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A finite-group averaging argument for lifting the prime-to-p inertia
constituents. The defect of the corrected matrices is a sum of products
of errors, hence the precision at least doubles. -/
noncomputable section
namespace NewProof.Local
open Matrix Graded IsLocalRing
variable {Γ R ι : Type} [Group Γ] [Fintype Γ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {c : R} {I : Ideal R} {a : ℕ}

def ratio (A : Γ → GL ι R) (g x : Γ) : Matrix ι ι R := (A (g*x)).val * (A x)⁻¹.val

def average (c : R) (A : Γ → GL ι R) (g : Γ) : Matrix ι ι R :=
  c • ∑ x, ratio A g x

def Approx (I : Ideal R) (a : ℕ) (A : Γ → GL ι R) : Prop :=
  ∀ g h, Deep I a ((A (g*h)).val-(A g).val*(A h).val)

omit [Fintype ι] [DecidableEq ι] [Group Γ] in
theorem average_const (hc : c * (Fintype.card Γ:R) = 1) (M : Matrix ι ι R) :
    c • (∑ _ : Γ, M) = M := by
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul R,← mul_smul,hc,one_smul]

omit [Fintype ι] [DecidableEq ι] [Group Γ] in
theorem average_deep (f : Γ → Matrix ι ι R) (hf : ∀ g, Deep I a (f g)) (c : R) :
    Deep I a (c • ∑ g, f g) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  exact (I^a).mul_mem_left _ (Submodule.sum_mem _ (fun g _ => hf g i j))

variable {A : Γ → GL ι R}

omit [Fintype Γ] in
theorem Approx.ratio (h : Approx I a A) (g x : Γ) :
    Deep I a (ratio A g x - (A g).val) := by
  have he := (h g x).mul_right (A x)⁻¹.val
  rwa [sub_mul,mul_assoc (A g).val,show (A x).val * (A x)⁻¹.val = 1 from (A x).val_inv,
    mul_one] at he

theorem Approx.close_avg (h : Approx I a A) (hc : c * (Fintype.card Γ:R) = 1) (g : Γ) :
    Deep I a (average c A g - (A g).val) := by
  have hd := average_deep _ (h.ratio g) c
  rwa [Finset.sum_sub_distrib,smul_sub,average_const hc] at hd

omit [Fintype Γ] in
theorem ratio_mul (A : Γ → GL ι R) (g h x : Γ) :
    ratio A g (h*x)*ratio A h x = ratio A (g*h) x := by
  unfold ratio
  rw [mul_assoc g h,mul_assoc,← mul_assoc (A (h*x))⁻¹.val,
    show (A (h*x))⁻¹.val * (A (h*x)).val = 1 from (A (h*x)).inv_val,one_mul]

theorem average_error (hc : c * (Fintype.card Γ:R) = 1) (A : Γ → GL ι R) (g h : Γ) :
    average c A (g*h) - average c A g * average c A h =
      c • ∑ x, (ratio A g (h*x) - average c A g) * (ratio A h x - (A h).val) := by
  have he : (∑ x, ratio A g (h*x)) = ∑ x, ratio A g x := Equiv.sum_comp (Equiv.mulLeft h) (ratio A g)
  simp only [sub_mul,mul_sub,ratio_mul,Finset.sum_sub_distrib,← Finset.sum_mul,
    ← Finset.mul_sum,he,smul_sub]
  rw [← Matrix.mul_smul (average c A g) c,← Matrix.smul_mul c (∑ x, ratio A g x),
    ← Matrix.smul_mul c (∑ _ : Γ, average c A g),average_const hc]
  change average c A (g*h) - average c A g * average c A h =
    average c A (g*h) - average c A g * average c A h -
      (average c A g * (A h).val - average c A g * (A h).val)
  abel

theorem Approx.improve (h : Approx I a A) (hc : c * (Fintype.card Γ:R) = 1) (g k : Γ) :
    Deep I (a+a) (average c A (g*k) - average c A g * average c A k) := by
  rw [average_error hc]
  apply average_deep
  intro x
  have hd := (h.ratio g (k*x)).sub (h.close_avg hc g)
  rw [sub_sub_sub_cancel_right] at hd
  exact hd.mul (h.ratio k x)

variable [IsLocalRing R]
local notation "m" => maximalIdeal R

theorem res_matrix_eq {X Y : Matrix ι ι R} :
    (residue R).mapMatrix X = (residue R).mapMatrix Y ↔ Deep m 1 (X-Y) := by
  constructor
  · intro h i j
    rw [pow_one]
    exact Ideal.Quotient.eq.mp (congrArg (fun Z : Matrix ι ι (ResidueField R) => Z i j) h)
  · intro h
    apply Matrix.ext
    intro i j
    have h' := h i j
    rw [pow_one] at h'
    exact Ideal.Quotient.eq.mpr h'

theorem Approx.units (h : Approx m a A) (ha : 1 ≤ a) (hc : c * (Fintype.card Γ:R) = 1)
    (g : Γ) : IsUnit (average c A g) := by
  rw [isUnit_iff_isUnit_det,← residue_ne_zero_iff_isUnit,RingHom.map_det,
    res_matrix_eq.mpr ((h.close_avg hc g).weaken ha)]
  exact (GeneralLinearGroup.det (GeneralLinearGroup.map (residue R) (A g))).ne_zero

/-- At each step the old precision is retained. -/
theorem Approx.step (h : Approx m a A) (ha : 1 ≤ a) (hc : c * (Fintype.card Γ:R) = 1) :
    ∃ B : Γ → GL ι R, Approx m (a+1) B ∧ ∀ g, Deep m a ((B g).val-(A g).val) :=
  ⟨fun g => (h.units ha hc g).unit,fun g k => (h.improve hc g k).weaken (by omega),
    h.close_avg hc⟩

end NewProof.Local
