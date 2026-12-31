module

public import NewProof.GradedDet

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Generation in a single layer. The diagonal coefficients need only span
the indicated layer over the residue field. In particular the subgroup need
not contain arbitrary residue scalar multiples of the diagonal terms. -/

noncomputable section
namespace NewProof.Graded
open Matrix
open scoped commutatorElement

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {I : Ideal R} {r s : ℕ} {H D : Subgroup (GL ι R)}

def diff (i j : ι) (x : R) := single i i x - single j j x

theorem covers_of_elements (i₀ : ι) (hr : 1 ≤ r)
    (roots : ∀ i j : ι, i ≠ j → ∀ x ∈ I ^ r, Term I r H (single i j x))
    (diags : ∀ i j : ι, i ≠ j → ∀ x ∈ I ^ r, Term I r H (diff i j x)) :
    Covers I r H := by
  intro X hX ht
  let e : R →+ Matrix ι ι R := singleAddMonoidHom i₀ i₀
  have hproj : ∀ Y : Matrix ι ι R, Deep I r Y → Term I r H (Y - e Y.trace) := by
    intro Y hy
    have he : Y - e Y.trace = ∑ i, ∑ j,
        (single i j (Y i j) - e (single i j (Y i j)).trace) := by
      conv_lhs => rw [matrix_eq_sum_single Y]
      simp only [trace_sum, map_sum, Finset.sum_sub_distrib]
    rw [he]
    apply Term.sum hr
    intro i _
    apply Term.sum hr
    intro j _
    by_cases hij : i = j
    · subst j
      rw [trace_single_eq_same]
      by_cases hi : i = i₀
      · subst i
        change Term I r H (single i₀ i₀ (Y i₀ i₀) - single i₀ i₀ (Y i₀ i₀))
        rw [sub_self]
        exact Term.zero
      · exact diags i i₀ hi _ (hy i i)
    · rw [trace_single_eq_of_ne i j _ hij, map_zero, sub_zero]
      exact roots i j hij _ (hy i j)
  have ht' : Term I r H (e X.trace) := Term.deep (Deep.single _ _ ht)
  simpa only [sub_add_cancel] using (hproj X hX).add hr ht'

/-- Lifts of a spanning set in I^r / I^(r+1) are sufficient for the diagonal marks.
The ideal join is exactly the assertion that every coefficient is a linear
combination of the lifts up to an error of degree r+1. -/
def Diagonals (I : Ideal R) (r : ℕ) (H : Subgroup (GL ι R)) : Prop :=
  ∃ S : Set R, I ^ r ≤ Ideal.span S ⊔ I ^ (r+1) ∧
    ∀ i : ι, ∀ x ∈ S, Term I r H (single i i x)

theorem Diagonals.mono (h : Diagonals I r H) (hHD : H ≤ D) : Diagonals I r D := by
  obtain ⟨S,hS,hm⟩ := h
  exact ⟨S,hS,fun i x hx => (hm i x hx).mono hHD⟩

theorem bracket_diag_root (hr : 1 ≤ r) (hs : 1 ≤ s)
    {i j : ι} (hij : i ≠ j) {x y : R}
    (hX : Term I r H (single i i x)) (hY : Term I s D (single i j y)) :
    Term I (r+s) ⁅H,D⁆ (single i j (x*y)) := by
  have h := hX.bracket hr hs hY
  rwa [single_mul_single_same, single_mul_single_of_ne _ _ _ _ hij.symm, sub_zero] at h

theorem bracket_root_root (hr : 1 ≤ r) (hs : 1 ≤ s)
    {i j : ι} {x y : R}
    (hX : Term I r H (single i j x)) (hY : Term I s D (single j i y)) :
    Term I (r+s) ⁅H,D⁆ (diff i j (x*y)) := by
  have h := hX.bracket hr hs hY
  rw [single_mul_single_same, single_mul_single_same, mul_comm y x] at h
  exact h

theorem comm_root (hr : 1 ≤ r) (hs : 1 ≤ s) (hm : Diagonals I r H)
    (hd : Covers I s D) {i j : ι} (hij : i ≠ j) {z : R} (hz : z ∈ I ^ (r+s)) :
    Term I (r+s) ⁅H,D⁆ (single i j z) := by
  obtain ⟨S,hS,hdiag⟩ := hm
  have hpos : 1 ≤ r+s := by omega
  have span : ∀ x ∈ Ideal.span S, ∀ y ∈ I ^ s,
      Term I (r+s) ⁅H,D⁆ (single i j (x*y)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact fun y hy => bracket_diag_root hr hs hij (hdiag i x hx) (hd.root hij hy)
    | zero =>
      intro y _
      rw [zero_mul, single_zero]
      exact Term.zero
    | add x x' _ _ hx hx' =>
      intro y hy
      rw [add_mul, single_add]
      exact (hx y hy).add hpos (hx' y hy)
    | smul a x _ hx =>
      intro y hy
      rw [smul_eq_mul, mul_comm a x, mul_assoc]
      exact hx _ ((I ^ s).mul_mem_left a hy)
  rw [pow_add] at hz
  refine Submodule.mul_induction_on (C := fun z => Term I (r+s) ⁅H,D⁆ (single i j z)) hz ?_ ?_
  · intro x hx y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (hS hx)
    rw [add_mul, single_add]
    have he : b*y ∈ I ^ (r+s+1) := by
      rw [show r+s+1 = (r+1)+s by omega, pow_add]
      exact Ideal.mul_mem_mul hb hy
    exact (span a ha y hy).add hpos (Term.deep (Deep.single _ _ he))
  · intro x y hx hy
    rw [single_add]
    exact hx.add hpos hy

theorem comm_diff (hr : 1 ≤ r) (hs : 1 ≤ s) (hh : Covers I r H)
    (hd : Covers I s D) {i j : ι} (hij : i ≠ j) {z : R} (hz : z ∈ I ^ (r+s)) :
    Term I (r+s) ⁅H,D⁆ (diff i j z) := by
  rw [pow_add] at hz
  refine Submodule.mul_induction_on (C := fun z => Term I (r+s) ⁅H,D⁆ (diff i j z)) hz ?_ ?_
  · intro x hx y hy
    exact bracket_root_root hr hs (hh.root hij hx) (hd.root hij.symm hy)
  · intro x y hx hy
    rw [show diff i j (x+y) = diff i j x + diff i j y by
      unfold diff; rw [single_add, single_add]; abel]
    exact hx.add (by omega) hy

theorem comm_covers (i₀ : ι) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hh : Covers I r H) (hm : Diagonals I r H) (hd : Covers I s D) :
    Covers I (r+s) ⁅H,D⁆ :=
  covers_of_elements i₀ (by omega)
    (fun _ _ hij _ hz => comm_root hr hs hm hd hij hz)
    (fun _ _ hij _ hz => comm_diff hr hs hh hd hij hz)

end NewProof.Graded
