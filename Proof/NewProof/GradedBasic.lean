module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.NoncommRing

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Matrix terms of arbitrary ideal-adic degree. Terms are represented by matrices
over the ring, and equality of terms is entrywise congruence one step deeper.
No choice of a coefficient field, principal ideal, or characteristic restriction. -/

noncomputable section
namespace NewProof.Graded
open Matrix
open scoped commutatorElement

variable {R ι : Type*} [CommRing R]
local notation "Mat" => Matrix ι ι R
variable {I : Ideal R} {r s : ℕ} {X Y Z : Matrix ι ι R}

def Deep (I : Ideal R) (r : ℕ) (X : Mat) : Prop := ∀ i j, X i j ∈ I ^ r

theorem Deep.zero : Deep I r (0 : Mat) := fun _ _ => (I ^ r).zero_mem

theorem Deep.weaken (hX : Deep I r X) (h : s ≤ r) : Deep I s X :=
  fun i j => Ideal.pow_le_pow_right h (hX i j)

theorem Deep.add (hX : Deep I r X) (hY : Deep I r Y) : Deep I r (X + Y) :=
  fun i j => (I ^ r).add_mem (hX i j) (hY i j)

theorem Deep.sub (hX : Deep I r X) (hY : Deep I r Y) : Deep I r (X - Y) :=
  fun i j => (I ^ r).sub_mem (hX i j) (hY i j)

theorem Deep.neg (hX : Deep I r X) : Deep I r (-X) :=
  fun i j => (I ^ r).neg_mem (hX i j)

theorem Deep.single [DecidableEq ι] (i j : ι) {x : R} (hx : x ∈ I ^ r) :
    Deep I r (Matrix.single i j x) := by
  intro a b
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := h
    simpa only [single_apply_same] using hx
  · rw [single_apply_of_ne _ _ _ _ _ h]
    exact (I ^ r).zero_mem

variable [Fintype ι]

theorem Deep.mul (hX : Deep I r X) (hY : Deep I s Y) : Deep I (r + s) (X * Y) := by
  intro i j
  rw [pow_add, Matrix.mul_apply]
  exact Submodule.sum_mem _ (fun k _ => Ideal.mul_mem_mul (hX i k) (hY k j))

theorem Deep.mul_right (hX : Deep I r X) (Y : Mat) : Deep I r (X * Y) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ (fun k _ => (I ^ r).mul_mem_right _ (hX i k))

theorem Deep.mul_left (hX : Deep I r X) (Y : Mat) : Deep I r (Y * X) := by
  intro i j
  rw [Matrix.mul_apply]
  exact Submodule.sum_mem _ (fun k _ => (I ^ r).mul_mem_left _ (hX k j))

theorem Deep.trace (hX : Deep I r X) : X.trace ∈ I ^ r :=
  Submodule.sum_mem _ fun i _ => hX i i

variable [DecidableEq ι]
local notation "G" => GL ι R
variable {A B : GL ι R} {H D : Subgroup (GL ι R)}

def principal (I : Ideal R) (r : ℕ) : Subgroup (GL ι R) :=
  (GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ r))).ker

def gamma (I : Ideal R) (r : ℕ) : Subgroup (GL ι R) :=
  principal I r ⊓ GeneralLinearGroup.det.ker

theorem mem_principal : A ∈ principal I r ↔ Deep I r (A.val - 1) := by
  let f := Ideal.Quotient.mk (I ^ r)
  change GeneralLinearGroup.map f A = 1 ↔ _
  have h : f.mapMatrix (1 : Mat) = 1 := map_one _
  constructor
  · intro ha i j
    have hv : f.mapMatrix A.val = 1 := congrArg Units.val ha
    exact Ideal.Quotient.eq.mp (show f (A.val i j) = f ((1 : Mat) i j)
      from congrArg (fun Z : Matrix ι ι (R ⧸ I ^ r) => Z i j) (hv.trans h.symm))
  · intro ha
    apply Units.ext
    change f.mapMatrix A.val = 1
    rw [← h]
    exact Matrix.ext fun i j => Ideal.Quotient.eq.mpr (ha i j)

theorem mem_gamma : A ∈ gamma I r ↔ Deep I r (A.val - 1) ∧ GeneralLinearGroup.det A = 1 :=
  and_congr_left' mem_principal

theorem principal_anti (h : r ≤ s) : principal (ι := ι) I s ≤ principal I r :=
  fun _ ha => mem_principal.mpr ((mem_principal.mp ha).weaken h)

theorem gamma_anti (h : r ≤ s) : gamma (ι := ι) I s ≤ gamma I r :=
  inf_le_inf_right _ (principal_anti h)

theorem gamma_principal : gamma (ι := ι) I r ≤ principal I r := inf_le_left

theorem Deep.inv (hA : Deep I r (A.val - 1)) : Deep I r (A⁻¹.val - 1) :=
  mem_principal.mp ((principal I r).inv_mem (mem_principal.mpr hA))

theorem comm_exact (A B : G) :
    (⁅A, B⁆ : G).val - 1 =
      ((A.val - 1) * (B.val - 1) - (B.val - 1) * (A.val - 1)) * A⁻¹.val * B⁻¹.val := by
  have h : B.val * A.val * A⁻¹.val * B⁻¹.val = 1 := by
    rw [mul_assoc B.val A.val, show A.val * A⁻¹.val = 1 from A.val_inv, mul_one,
      show B.val * B⁻¹.val = 1 from B.val_inv]
  calc
    _ = (A.val * B.val - B.val * A.val) * A⁻¹.val * B⁻¹.val := by
      rw [sub_mul, sub_mul, h]
      rfl
    _ = _ := by noncomm_ring

omit [DecidableEq ι] in
theorem bracket_deep (hX : Deep I r X) (hY : Deep I s Y) :
    Deep I (r+s) (X * Y - Y * X) :=
  (hX.mul hY).sub ((hY.mul hX).weaken (by omega))

theorem comm_deep (hA : Deep I r (A.val - 1)) (hB : Deep I s (B.val - 1)) :
    Deep I (r+s) ((⁅A,B⁆ : G).val - 1) := by
  rw [comm_exact]
  exact ((bracket_deep hA hB).mul_right _).mul_right _

theorem comm_det (A B : G) : GeneralLinearGroup.det ⁅A,B⁆ = 1 := by
  simp [commutatorElement_def, mul_assoc]

theorem comm_le_gamma (hH : H ≤ principal I r) (hD : D ≤ principal I s) :
    ⁅H,D⁆ ≤ gamma I (r+s) := by
  apply Subgroup.commutator_le.mpr
  intro A hA B hB
  exact mem_gamma.mpr ⟨comm_deep (mem_principal.mp (hH hA)) (mem_principal.mp (hD hB)),
    comm_det A B⟩

/-- The matrix X represents a degree r term of an element of H. -/
def Term (I : Ideal R) (r : ℕ) (H : Subgroup G) (X : Mat) : Prop :=
  Deep I r X ∧ ∃ A ∈ H, Deep I (r + 1) ((A.val - 1) - X)

omit [Fintype ι] [DecidableEq ι] in
theorem Deep.recover (hX : Deep I r X) (h : Deep I (r+1) (Y - X)) : Deep I r Y := by
  simpa only [sub_add_cancel] using (h.weaken (Nat.le_succ r)).add hX

theorem Term.zero : Term I r H 0 := by
  refine ⟨Deep.zero, 1, H.one_mem, ?_⟩
  simp only [Units.val_one, sub_self]
  exact Deep.zero

theorem Term.deep (h : Deep I (r+1) X) : Term I r H X := by
  refine ⟨h.weaken (Nat.le_succ r), 1, H.one_mem, ?_⟩
  simpa only [Units.val_one, sub_self, zero_sub] using h.neg

theorem Term.mono (h : Term I r H X) (hHD : H ≤ D) : Term I r D X := by
  obtain ⟨hx,A,ha,he⟩ := h
  exact ⟨hx,A,hHD ha,he⟩

theorem Term.congr (h : Term I r H X) (he : Deep I (r+1) (Y - X)) : Term I r H Y := by
  obtain ⟨hx,A,ha,hae⟩ := h
  exact ⟨hx.recover he,A,ha,by simpa only [sub_sub_sub_cancel_right] using hae.sub he⟩

theorem Term.add (hr : 1 ≤ r) (hX : Term I r H X) (hY : Term I r H Y) :
    Term I r H (X+Y) := by
  obtain ⟨hx,A,ha,hae⟩ := hX
  obtain ⟨hy,B,hb,hbe⟩ := hY
  refine ⟨hx.add hy,A*B,H.mul_mem ha hb,?_⟩
  have ht := (hx.recover hae).mul (hy.recover hbe)
  rw [show (A * B).val - 1 - (X + Y) = (A.val - 1 - X) + (B.val - 1 - Y) +
      (A.val - 1) * (B.val - 1) by rw [Units.val_mul]; noncomm_ring]
  exact (hae.add hbe).add (ht.weaken (by omega))

theorem Term.neg (hr : 1 ≤ r) (hX : Term I r H X) : Term I r H (-X) := by
  obtain ⟨hx,A,ha,hae⟩ := hX
  refine ⟨hx.neg,A⁻¹,H.inv_mem ha,?_⟩
  have h := hx.recover hae
  have ht := h.mul h.inv
  rw [show A⁻¹.val - 1 - -X = -(A.val - 1 - X) - (A.val - 1) * (A⁻¹.val - 1) by
    rw [sub_mul, mul_sub, show A.val * A⁻¹.val = 1 from A.val_inv, mul_one, one_mul]; abel]
  exact hae.neg.sub (ht.weaken (by omega))

theorem Term.sub (hr : 1 ≤ r) (hX : Term I r H X) (hY : Term I r H Y) :
    Term I r H (X-Y) := by
  rw [sub_eq_add_neg]; exact hX.add hr (hY.neg hr)

theorem Term.sum {α : Type*} (hr : 1 ≤ r) (t : Finset α) (f : α → Mat)
    (h : ∀ a ∈ t, Term I r H (f a)) : Term I r H (∑ a ∈ t, f a) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Term.zero
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add hr
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

omit [DecidableEq ι] in
theorem Deep.mul_congr {U V : Matrix ι ι R} (hx : Deep I r X) (hy : Deep I s Y)
    (hu : Deep I (r+1) (U-X)) (hv : Deep I (s+1) (V-Y)) :
    Deep I (r+s+1) (U*V-X*Y) := by
  rw [show U*V-X*Y = (U-X)*V+X*(V-Y) by noncomm_ring]
  exact ((hu.mul (hy.recover hv)).weaken (by omega)).add ((hx.mul hv).weaken (by omega))

theorem comm_leading (hr : 1 ≤ r) (hs : 1 ≤ s) (hx : Deep I r X) (hy : Deep I s Y)
    (ha : Deep I (r+1) (A.val-1-X)) (hb : Deep I (s+1) (B.val-1-Y)) :
    Deep I (r+s+1) ((⁅A,B⁆ : G).val-1-(X*Y-Y*X)) := by
  let P := (A.val-1)*(B.val-1)-(B.val-1)*(A.val-1)
  have hA := hx.recover ha
  have hB := hy.recover hb
  have hp : Deep I (r+s) P := bracket_deep hA hB
  have he : Deep I (r+s+1) (P-(X*Y-Y*X)) := by
    dsimp only [P]
    rw [sub_sub_sub_comm]
    exact (hx.mul_congr hy ha hb).sub ((hy.mul_congr hx hb ha).weaken (by omega))
  rw [comm_exact]
  change Deep I (r+s+1) (P*A⁻¹.val*B⁻¹.val-(X*Y-Y*X))
  rw [show P*A⁻¹.val*B⁻¹.val-(X*Y-Y*X) =
    P*A⁻¹.val*(B⁻¹.val-1)+P*(A⁻¹.val-1)+(P-(X*Y-Y*X)) by noncomm_ring]
  exact (((hp.mul_right _).mul (hB.inv.weaken hs)).add (hp.mul (hA.inv.weaken hr))).add he

theorem Term.bracket (hr : 1 ≤ r) (hs : 1 ≤ s) (hX : Term I r H X) (hY : Term I s D Y) :
    Term I (r+s) ⁅H,D⁆ (X*Y-Y*X) := by
  obtain ⟨hx,A,ha,hae⟩ := hX
  obtain ⟨hy,B,hb,hbe⟩ := hY
  exact ⟨bracket_deep hx hy, ⁅A,B⁆, Subgroup.commutator_mem_commutator ha hb,
    comm_leading hr hs hx hy hae hbe⟩

/-- Coordinate description of all trace-zero terms in degree r, allowing arbitrary
representatives of the entries modulo the next power. -/
def Covers (I : Ideal R) (r : ℕ) (H : Subgroup (GL ι R)) : Prop :=
  ∀ X : Mat, Deep I r X → X.trace ∈ I ^ (r+1) → Term I r H X

theorem Covers.mono (h : Covers I r H) (hHD : H ≤ D) : Covers I r D :=
  fun X hx ht => (h X hx ht).mono hHD

theorem Covers.root (h : Covers I r H) {i j : ι} (hij : i ≠ j) {x : R} (hx : x ∈ I ^ r) :
    Term I r H (single i j x) := by
  apply h _ (Deep.single i j hx)
  rw [trace_single_eq_of_ne i j x hij]
  exact (I ^ (r+1)).zero_mem

end NewProof.Graded
