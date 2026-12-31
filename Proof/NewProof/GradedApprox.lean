module

public import NewProof.GradedLayer

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Successive approximation in determinant-one subgroups and exact generation
when the ideal is nilpotent. -/

noncomputable section
namespace NewProof.Graded
open Matrix IsLocalRing
open scoped commutatorElement
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {I : Ideal R} {r s : ℕ} {H D : Subgroup (GL ι R)} {A B : GL ι R}

/-- Every trace-zero term is attained in every degree at least r. -/
def AllLayers (I : Ideal R) (r : ℕ) (H : Subgroup (GL ι R)) : Prop :=
  ∀ j, r ≤ j → Covers I j H

/-- A subgroup which supplies one degree can remove it from a given element. -/
theorem cancel_one (hr : 1 ≤ r) (hd : H ≤ GeneralLinearGroup.det.ker)
    (h : Covers I r H) (ha : A ∈ gamma I r) :
    ∃ B ∈ H, B⁻¹*A ∈ gamma I (r+1) := by
  obtain ⟨-, B, hb, he⟩ := h _ (mem_gamma.mp ha).1 (trace_gamma hr ha)
  refine ⟨B,hb,mem_gamma.mpr ⟨?_,?_⟩⟩
  · rw [sub_sub_sub_cancel_right] at he
    have ht := he.neg.mul_left B⁻¹.val
    rw [neg_sub, mul_sub, show B⁻¹.val * B.val = 1 from B.inv_val] at ht
    exact ht
  · rw [map_mul, map_inv, (mem_gamma.mp ha).2,
      show GeneralLinearGroup.det B = 1 from hd hb, inv_one, one_mul]

theorem approximate (hr : 1 ≤ r) (hle : H ≤ gamma I r) (h : AllLayers I r H)
    (ha : A ∈ gamma I r) (N : ℕ) :
    ∃ B ∈ H, B⁻¹*A ∈ gamma I N := by
  suffices ∀ d, ∃ B ∈ H, B⁻¹*A ∈ gamma I (r+d) by
    obtain ⟨B,hb,he⟩ := this N
    exact ⟨B,hb,gamma_anti (Nat.le_add_left N r) he⟩
  intro d
  induction d with
  | zero =>
    refine ⟨1,H.one_mem,?_⟩
    simpa using ha
  | succ d ih =>
    obtain ⟨B,hb,he⟩ := ih
    obtain ⟨C,hc,he'⟩ := cancel_one (by omega) (hle.trans inf_le_right)
        (h (r+d) (by omega)) he
    refine ⟨B*C,H.mul_mem hb hc,?_⟩
    rwa [_root_.mul_inv_rev, mul_assoc]

theorem gamma_eq_of_nilpotent (hnil : IsNilpotent I) (hr : 1 ≤ r)
    (hle : H ≤ gamma I r) (h : AllLayers I r H) : H = gamma I r := by
  apply le_antisymm hle
  intro A ha
  obtain ⟨N,hN⟩ := hnil
  obtain ⟨B,hb,he⟩ := approximate hr hle h ha N
  have he' : B⁻¹*A = 1 := by
    apply Units.ext
    apply sub_eq_zero.mp
    apply Matrix.ext
    intro i j
    have hentry := (mem_gamma.mp he).1 i j
    rw [hN] at hentry
    exact hentry
  rwa [← inv_mul_eq_one.mp he']

theorem comm_le_of_normalized (hn : H ≤ Subgroup.normalizer (D : Set (GL ι R))) :
    ⁅H,D⁆ ≤ D := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  exact D.mul_mem ((Subgroup.mem_normalizer_iff.mp (hn hx) y).mp hy) (D.inv_mem hy)

theorem iterate_layers (i₀ : ι) (hh : Covers I 1 H) (hm : Diagonals I 1 H)
    (hd : Covers I 1 D) (hn : ⁅H,D⁆ ≤ D) : AllLayers I 1 D := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hd
  | succ j hj ih =>
    rw [Nat.add_comm]
    exact (comm_covers i₀ le_rfl hj hh hm ih).mono hn

theorem self_comm_layers (i₀ : ι) (hh : Covers I 1 H) (hm : Diagonals I 1 H) :
    AllLayers I 2 ⁅H,H⁆ := by
  intro j hj
  have hd := iterate_layers i₀ hh hm hh (Subgroup.commutator_le_self H)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 2+d = 1+(1+d) by omega]
  exact comm_covers i₀ le_rfl (by omega) hh hm (hd _ (by omega))

theorem self_comm_le (hle : H ≤ principal I 1) :
    ⁅H,H⁆ ≤ gamma I 2 := by
  have h := comm_le_gamma hle hle
  rw [show 1 + 1 = 2 by decide] at h
  exact h

theorem self_comm_nilpotent (i₀ : ι) (hnil : IsNilpotent I)
    (hle : H ≤ principal I 1) (hh : Covers I 1 H) (hm : Diagonals I 1 H) :
    ⁅H,H⁆ = gamma I 2 :=
  gamma_eq_of_nilpotent (r:=2) (H:=⁅H,H⁆) hnil (by decide) (self_comm_le hle) (self_comm_layers i₀ hh hm)

theorem normalized_nilpotent (i₀ : ι) (hnil : IsNilpotent I)
    (hdle : D ≤ gamma I 1) (hh : Covers I 1 H) (hm : Diagonals I 1 H)
    (hd : Covers I 1 D) (hn : H ≤ Subgroup.normalizer (D : Set (GL ι R))) :
    D = gamma I 1 :=
  gamma_eq_of_nilpotent hnil le_rfl hdle
    (iterate_layers i₀ hh hm hd (comm_le_of_normalized hn))

variable [IsLocalRing R]

theorem comm_layers (i₀ : ι) (hI : I ≤ maximalIdeal R)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hh : Covers I r H) (hm : Diagonals I r H) :
    AllLayers I (r+s) ⁅H,gamma (ι := ι) I s⁆ := by
  intro j hj
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_assoc]
  exact (comm_covers i₀ hr (show 1 ≤ s+d by omega) hh hm (gamma_covers i₀ hI (by omega))).mono
    (Subgroup.commutator_mono le_rfl (gamma_anti (Nat.le_add_right _ _)))

theorem comm_nilpotent (i₀ : ι) (hI : I ≤ maximalIdeal R) (hnil : IsNilpotent I)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (hle : H ≤ principal I r)
    (hh : Covers I r H) (hm : Diagonals I r H) :
    ⁅H,gamma (ι := ι) I s⁆ = gamma I (r+s) :=
  gamma_eq_of_nilpotent hnil (by omega) (comm_le_gamma hle gamma_principal)
    (comm_layers i₀ hI hr hs hh hm)

theorem normalized_of_surj (i₀ : ι) (hI : I ≤ maximalIdeal R)
    (hsurj : ∀ A ∈ gamma (ι := ι) I 1, ∃ B ∈ D, B⁻¹*A ∈ gamma I 2) :
    Covers I 1 D := by
  intro X hx ht
  obtain ⟨-,A,ha,he⟩ := gamma_covers i₀ hI le_rfl X hx ht
  obtain ⟨B,hb,hba⟩ := hsurj A ha
  have h' := (mem_gamma.mp hba).1.mul_left B.val
  rw [mul_sub,Units.val_mul,← mul_assoc,
    show B.val*B⁻¹.val = 1 from B.val_inv,one_mul,mul_one] at h'
  refine ⟨hx,B,hb,?_⟩
  rw [show B.val - 1 - X = (A.val - 1 - X) - (A.val-B.val) by abel]
  exact he.sub h'

end NewProof.Graded
