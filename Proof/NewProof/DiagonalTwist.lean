module

public import NewProof.DiagonalMatrix
public import Mathlib.Tactic.Group

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Restriction and descent for the twisted scalar quotient

The restriction-inflation argument is proved directly on cocycles, so the
twist is retained on the full joint group, including outside the marked
subgroup.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix

variable {n S J : Type*} [DecidableEq n] [CommRing S] [Group J]

theorem Congr.scale {A B : Matrix n n S} (h : Congr A B) (c : S) :
    Congr (c • A) (c • B) := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨c*u, by rw [smul_add, smul_smul]⟩

variable [Fintype n] {P : J →* GL n S} {χ : J →* Sˣ} {f : J → Matrix n n S}

def twist (P : J →* GL n S) (χ : J →* Sˣ) (g : J) (X : Matrix n n S) :=
  (χ g).val • ad (P g) X

def Twisted (P : J →* GL n S) (χ : J →* Sˣ) (f : J → Matrix n n S) : Prop :=
  ∀ x y, Congr (f (x*y)) (f x + twist P χ x (f y))

def twBoundary (P : J →* GL n S) (χ : J →* Sˣ) (X : Matrix n n S) (g : J) :=
  twist P χ g X - X

theorem twist_mul (a b : J) (X : Matrix n n S) :
    twist P χ (a*b) X = twist P χ a (twist P χ b X) := by
  simp only [twist, map_mul, Units.val_mul, ad_mul, ad_smul, smul_smul]

theorem twist_sub (a : J) (X Y : Matrix n n S) :
    twist P χ a (X-Y) = twist P χ a X - twist P χ a Y := by
  rw [twist, ad_sub, smul_sub]; rfl

theorem twist_smul (a : J) (c : S) (X : Matrix n n S) :
    twist P χ a (c • X) = c • twist P χ a X := by
  rw [twist, ad_smul, smul_comm, twist]

theorem Twisted.scale (hf : Twisted P χ f) (c : S) : Twisted P χ (fun g => c • f g) := by
  intro a b
  rw [twist_smul, ← smul_add]
  exact (hf a b).scale c

theorem Twisted.adjust (hf : Twisted P χ f) (X : Matrix n n S) :
    Twisted P χ (fun g => f g - twBoundary P χ X g) := by
  intro a b
  apply ((hf a b).sub (Congr.refl (twBoundary P χ X (a*b)))).trans
  apply Congr.of_eq
  simp only [twBoundary, twist_mul, twist_sub]
  abel

theorem Twisted.fixed (hf : Twisted P χ f) {a b x : J} (he : x*a = b*x)
    (ha : Congr (f a) 0) (hb : Congr (f b) 0) : Congr (twist P χ b (f x)) (f x) := by
  have eqn := ((hf b x).symm.trans ((Congr.of_eq (congrArg f he.symm)).trans (hf x a)))
  have hh := (hb.add (Congr.refl _)).symm.trans (eqn.trans
    ((Congr.refl _).add ((ha.ad_apply (P x)).scale (χ x).val)))
  simpa only [ad_zero, smul_zero, add_zero, zero_add, twist] using hh

theorem Twisted.restrict (hf : Twisted P χ f) {H : Subgroup J}
    (hχ : ∀ h ∈ H, χ h = 1) :
    Crossed (P.comp H.subtype) (fun h : H => f h.val) := by
  intro a b
  have he := hf a.val b.val
  rw [twist, hχ _ a.prop, Units.val_one, one_smul] at he
  exact he

theorem Twisted.effect (hf : Twisted P χ f) {H : Subgroup J} [H.Normal]
    (hχ : ∀ h ∈ H, χ h = 1) (t : S) {b c l : ℕ} (hl : b+c ≤ l)
    (hrest : ∃ X, ∀ h ∈ H, Congr (t^b • f h) (boundary P X h))
    (hfix : ∀ Y, (∀ h ∈ H, Congr (ad (P h) Y) Y) → Congr (t^c • Y) 0) :
    ∃ B, ∀ g, Congr (t^l • f g) (twBoundary P χ B g) := by
  obtain ⟨X, hX⟩ := hrest
  let D := fun g => t^b • f g - twBoundary P χ X g
  have hd : Twisted P χ D := (hf.scale _).adjust X
  have hz (h : J) (hh : h ∈ H) : Congr (D h) 0 := by
    have he := (hX h hh).sub (Congr.refl (boundary P X h))
    rw [sub_self] at he
    unfold D
    rw [twBoundary, twist, hχ _ hh, Units.val_one, one_smul]
    exact he
  have hk (g : J) : Congr (t^c • D g) 0 := by
    apply hfix
    intro h hh
    have hp : g⁻¹*h*g ∈ H := by
      simpa using (inferInstance : H.Normal).conj_mem h hh g⁻¹
    have he := hd.fixed (show g*(g⁻¹*h*g) = h*g by group) (hz _ hp) (hz h hh)
    rw [twist, hχ _ hh, Units.val_one, one_smul] at he
    exact he
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨t^(m+c) • X, fun g => ?_⟩
  have he := (hk g).scale (t^m)
  unfold D twBoundary at he
  rw [smul_zero, smul_smul, ← pow_add, smul_sub, smul_smul, ← pow_add,
    show m+c+b = b+c+m by omega, smul_sub, ← twist_smul] at he
  have h := he.add (Congr.refl (twBoundary P χ (t^(m+c) • X) g))
  rw [zero_add] at h
  unfold twBoundary at h ⊢
  rw [sub_add_cancel] at h
  exact h

theorem congr_of_quotient {G Q : Type*} [Group G] [Group Q]
    {ρ : G →* GL n S} {F : G → Matrix n n S} (hF : Crossed ρ F) (q : G →* Q)
    (hk : ∀ h, q h = 1 → Congr (F h) 0) {a b : G} (he : q a = q b) :
    Congr (F a) (F b) := by
  have h := hk (b⁻¹*a) (by rw [map_mul, map_inv, ← he, inv_mul_cancel])
  have ht := (hF b (b⁻¹*a)).trans ((Congr.refl _).add (h.ad_apply (ρ b)))
  simpa only [mul_inv_cancel_left, ad_zero, add_zero] using ht

#print axioms Twisted.effect
end NewProof.Diagonal
