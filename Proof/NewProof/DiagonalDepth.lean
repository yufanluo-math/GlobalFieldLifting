module

public import NewProof.DiagonalTwist
public import NewProof.GradedBasic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Vanishing at joint depth w + 1

The filtration on quotient-matrix representatives is by the existence
of a scalar translate with deep entries. The commutator raises this
filtration by one, also in residue characteristic two.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix Graded
open scoped commutatorElement

variable {n S G : Type*} [DecidableEq n] [CommRing S] [Group G]
    {I : Ideal S} {X Y : Matrix n n S} {l m : ℕ}

def Vanishes (I : Ideal S) (l : ℕ) (X : Matrix n n S) : Prop :=
  ∃ Z, Deep I l Z ∧ Congr X Z

theorem Vanishes.congr (h : Vanishes I l X) (he : Congr Y X) : Vanishes I l Y := by
  obtain ⟨Z, hZ, hc⟩ := h
  exact ⟨Z,hZ,he.trans hc⟩

theorem Vanishes.add (h : Vanishes I l X) (k : Vanishes I l Y) : Vanishes I l (X+Y) := by
  obtain ⟨Z, hZ, hc⟩ := h
  obtain ⟨W, hW, hd⟩ := k
  exact ⟨Z+W,hZ.add hW,hc.add hd⟩

theorem Vanishes.sub (h : Vanishes I l X) (k : Vanishes I l Y) : Vanishes I l (X-Y) := by
  obtain ⟨Z, hZ, hc⟩ := h
  obtain ⟨W, hW, hd⟩ := k
  exact ⟨Z-W,hZ.sub hW,hc.sub hd⟩

theorem vanish_zero (X : Matrix n n S) : Vanishes I 0 X :=
  ⟨X, fun _ _ => by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top, Congr.refl _⟩

theorem vanish_scalar (h : Vanishes I l X) (hl : I^l = ⊥) : Congr X 0 := by
  obtain ⟨Z,hZ,hc⟩ := h
  have he : Z = 0 := by
    ext i j
    have hz := hZ i j
    rw [hl] at hz
    exact hz
  exact he ▸ hc

variable [Fintype n] {P : G →* GL n S} {f : G → Matrix n n S}

theorem Vanishes.action (h : Vanishes I l X) (a : GL n S) : Vanishes I l (ad a X) := by
  obtain ⟨Z,hZ,hc⟩ := h
  exact ⟨_, (hZ.mul_left a.val).mul_right a⁻¹.val, hc.ad_apply _⟩

theorem Vanishes.raise {a : GL n S} (h : Vanishes I m X) (ha : a ∈ principal I l) :
    Vanishes I (l+m) (ad a X - X) := by
  obtain ⟨Z,hZ,hc⟩ := h
  refine ⟨ad a Z - Z, ?_, (hc.ad_apply a).sub hc⟩
  have he : ad a Z - Z = ((a.val-1)*Z - Z*(a.val-1))*a⁻¹.val := by
    rw [ad, Matrix.sub_mul a.val 1 Z, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, sub_sub_sub_cancel_right,
      Matrix.sub_mul, Matrix.mul_assoc Z a.val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_one]
  rw [he]
  exact (bracket_deep (mem_principal.mp ha) hZ).mul_right _

def vanishingSubgroup (hf : Crossed P f) (I : Ideal S) (l : ℕ) : Subgroup G where
  carrier := {g | Vanishes I l (f g)}
  one_mem' := ⟨0, Deep.zero, hf.one⟩
  mul_mem' := by
    intro a b ha hb
    exact (Vanishes.add ha (Vanishes.action hb (P a))).congr (hf a b)
  inv_mem' := by
    intro a ha
    have he := hf a⁻¹ a
    rw [inv_mul_cancel] at he
    have hh := (he.symm.trans hf.one).sub (Congr.refl (ad (P a⁻¹) (f a)))
    rw [add_sub_cancel_right] at hh
    exact (Vanishes.sub (show Vanishes I l 0 from ⟨0, Deep.zero, Congr.refl _⟩)
      (Vanishes.action ha (P a⁻¹))).congr hh

theorem comm_vanish (hf : Crossed P f) {x y : G} (hx : P x ∈ principal I 1)
    (hy : P y ∈ principal I (l+1)) (hv : Vanishes I l (f y)) :
    Vanishes I (l+1) (f ⁅x,y⁆) := by
  let b := x*y*x⁻¹
  have hb : P b ∈ principal I (l+1) := by
    unfold b
    rw [map_mul, map_mul, map_inv]
    exact (show (principal (ι := n) I (l+1)).Normal by unfold principal; infer_instance).conj_mem _ hy _
  have hc : P ⁅x,y⁆ ∈ principal I (l+1) := by
    rw [commutatorElement_def, map_mul, map_inv]
    exact (principal I (l+1)).mul_mem hb ((principal I (l+1)).inv_mem hy)
  have he := hf.covariance (show x*y = b*x by unfold b; group)
  have he' := hf ⁅x,y⁆ y
  rw [show ⁅x,y⁆*y = b by unfold b; rw [commutatorElement_def]; group] at he'
  have he'' := (he'.symm.trans he).sub (Congr.refl (ad (P ⁅x,y⁆) (f y)))
  rw [add_sub_cancel_right] at he''
  have h₁ := hv.raise hx
  rw [Nat.add_comm 1 l] at h₁
  have h₂ := (vanish_zero (f x)).raise hb
  have h₃ := (vanish_zero (f y)).raise hc
  exact ((h₁.sub h₂).sub h₃).congr (he''.trans (Congr.of_eq (by abel)))

theorem kills_last (hf : Crossed P f) (Γ : ℕ → Subgroup G)
    (hP : ∀ x, P x ∈ principal I 1)
    (hΓ : ∀ l ≥ 1, ∀ y ∈ Γ l, P y ∈ principal I l)
    (hcomm : ∀ l ≥ 1, Γ (l+1) ≤ ⁅(⊤ : Subgroup G), Γ l⁆)
    {w : ℕ} (hw : I^w = ⊥) : ∀ g ∈ Γ (w+1), Congr (f g) 0 := by
  have hk (l : ℕ) : Γ (l+1) ≤ vanishingSubgroup hf I l := by
    induction l with
    | zero => exact fun g _ => vanish_zero (f g)
    | succ l ih =>
      apply (hcomm (l+1) (Nat.succ_pos _)).trans
      apply Subgroup.commutator_le.mpr
      intro x _ y hy
      exact comm_vanish hf (hP x) (hΓ _ (Nat.succ_pos _) y hy) (ih hy)
  exact fun _ hg => vanish_scalar (hk w hg) hw

#print axioms kills_last
end NewProof.Diagonal
