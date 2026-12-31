module

public import NewProof.DiagonalKummer
public import NewProof.DiagonalFinite

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Local cup products and the Frobenius test

This file works on actual local cochains, with the arithmetic invariant
and inertia generator normalized by the scalar Kummer lemma.
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix Graded

variable {n K J S R E Δ : Type*} [Fintype n] [DecidableEq n] [Group J]
    [Group K] [TopologicalSpace K] [CommGroup E] [CommGroup Δ]
    [CommRing S] [CommRing R] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) S]
    {τ : K} {χ : J →* (ZMod p)ˣ} {u : K → ZMod p}
    {inv : (K → K → ZMod p) → ZMod p}
    {ι : K →* J} {η : J → Dual n S p} {σ : J →* GL n S}

abbrev frobeniusClass (u : K → ZMod p) (D : sl n S) (x : K) :=
  slScale (algebraMap (ZMod p) S (u x)) D

def cup (σ : J →* GL n S) (χ : J →* (ZMod p)ˣ) (ι : K →* J)
    (z : K → sl n S) (η : J → Dual n S p) (x y : K) : ZMod p :=
  (χ (ι x)).val * η (ι y) (slConj (σ (ι x))⁻¹ (z x))

theorem fixed_frobenius_pairing (h : Kummer E τ (χ.comp ι) u inv)
    (hc : IsLocallyConstant (fun x => ι x)) (hη : DualCrossed σ χ η)
    (D : sl n S) (hD : ∀ x, slConj (σ (ι x))⁻¹ D = D) :
    inv (cup σ χ ι (frobeniusClass u D) η) = η (ι τ) D := by
  let κ := fun x => η (ι x) D
  have hκ (x y : K) : κ (x*y) = κ x + (χ.comp ι x).val * κ y := by
    unfold κ
    rw [map_mul,hη,hD]; rfl
  have he : cup σ χ ι (frobeniusClass u D) η =
      fun x y => u x * ((χ.comp ι x).val * κ y) := by
    funext x y
    have hx : slConj (σ (ι x))⁻¹ (frobeniusClass u D x) = frobeniusClass u D x := by
      apply Subtype.ext
      change ad _ (_ • D.val) = _ • D.val
      rw [ad_smul, show ad (σ (ι x))⁻¹ D.val = D.val from congrArg Subtype.val (hD x)]
    have hlin : η (ι y) (frobeniusClass u D x) = u x * η (ι y) D := by
      have hh : frobeniusClass u D x = (u x).val • D := by
        apply Subtype.ext
        change algebraMap (ZMod p) S (u x) • D.val = (u x).val • D.val
        have he : algebraMap (ZMod p) S (u x) = ((u x).val : S) := by
          rw [← map_natCast (algebraMap (ZMod p) S), ZMod.natCast_zmod_val]
        rw [he, Nat.cast_smul_eq_nsmul]
      rw [hh,map_nsmul,nsmul_eq_mul,ZMod.natCast_zmod_val]
    rw [cup,hx,hlin,mul_left_comm]
    rfl
  rw [he]
  exact h.fixed (hc.comp (fun j => η j D)) hκ

theorem ad_diagonal (A : GL n R) (a : n → R) (ha : A.val = diagonal a)
    (D : Matrix n n R) (hd : ∀ i j, i ≠ j → D i j = 0) : ad A D = D := by
  have h : A.val * D = D * A.val := by
    ext i j
    rw [ha,diagonal_mul,mul_diagonal]
    by_cases hij : i = j
    · rw [hij,mul_comm]
    · rw [hd i j hij,mul_zero,zero_mul]
  rw [ad,h,Matrix.mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,Matrix.mul_one]

theorem ad_diagonal_map (q : R →+* S) (A : GL n R) (a : n → R)
    (ha : A.val = diagonal a) (D : Matrix n n S) (hd : ∀ i j, i ≠ j → D i j = 0) :
    ad (GeneralLinearGroup.map q A) D = D := by
  apply ad_diagonal _ (q ∘ a) _ D hd
  ext i j
  change q (A.val i j) = _
  by_cases h : i = j
  · subst j; simp [ha]
  · simp [ha,diagonal_apply_ne _ h]

def stabilizer (q : R →+* S) (D : Matrix n n S) : Subgroup (GL n R) where
  carrier := { A | ad (GeneralLinearGroup.map q A) D = D }
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul,ad_mul,hy,hx]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    have h := congrArg (ad (GeneralLinearGroup.map q x⁻¹)) hx
    rw [← ad_mul, ← map_mul, inv_mul_cancel,map_one,ad_one] at h
    exact h.symm

theorem stable_on_pair (q : R →+* S) (A B g : GL n R)
    (ha : ∃ a, (g⁻¹*A*g).val = diagonal a) (hb : ∃ b, (g⁻¹*B*g).val = diagonal b)
    (D : sl n S) (hd : ∀ i j, i ≠ j → D.val i j = 0)
    {Z : GL n R} (hz : Z ∈ Subgroup.closure ({A,B} : Set (GL n R))) :
    slConj (GeneralLinearGroup.map q Z)⁻¹ (slConj (GeneralLinearGroup.map q g) D) =
      slConj (GeneralLinearGroup.map q g) D := by
  let H := stabilizer q (ad (GeneralLinearGroup.map q g) D.val)
  have h (M : GL n R) (hm : ∃ a, (g⁻¹*M*g).val = diagonal a) : M ∈ H := by
    obtain ⟨a,he⟩ := hm
    have hh := congrArg (ad (GeneralLinearGroup.map q g)) (ad_diagonal_map q _ a he _ hd)
    rw [← ad_mul, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
      map_mul,ad_mul] at hh
    exact hh
  have hH : Subgroup.closure ({A,B} : Set (GL n R)) ≤ H := by
    apply (Subgroup.closure_le H).mpr
    intro x hx
    rcases hx with rfl | hx
    · exact h _ ha
    · exact (show x = B from hx) ▸ h _ hb
  apply Subtype.ext
  rw [← map_inv]
  exact H.inv_mem (hH hz)

variable {P : J →* GL n R} {δ : J →* Δ} {π : R} {v : Rˣ} {z : Δ} {q : R →+* S}

/-- One marked diagonal prime of type i. The image-generation clause is
the tame presentation on the finite matrix image. The last clause tests
the cup products of the unramified diagonal Frobenius classes. -/
def PrimeInput (K E : Type*) [Group K] [TopologicalSpace K] [CommGroup E]
    (P : J →* GL n R) (δ : J →* Δ) (π : R) (v : Rˣ) (z : Δ) (q : R →+* S)
    (χ : J →* (ZMod p)ˣ) (η : J → Dual n S p) (i : n) : Prop :=
  ∃ (ι : K →* J) (τ φ : K) (g : GL n R) (u : K → ZMod p)
    (inv : (K → K → ZMod p) → ZMod p),
    Nonempty (Kummer E τ (χ.comp ι) u inv) ∧ u φ = 1 ∧ u τ = 0 ∧
    IsLocallyConstant (fun x => ι x) ∧ g ∈ principal (Ideal.span {π}) 1 ∧
    P (ι τ) = g * marker i v * g⁻¹ ∧ δ (ι τ) = z ∧
    (∃ b, (g⁻¹*P (ι φ)*g).val = diagonal b) ∧
    (∀ x, P (ι x) ∈ Subgroup.closure ({P (ι τ),P (ι φ)} : Set (GL n R))) ∧
    ∀ D : sl n S, (∀ a b, a ≠ b → D.val a b = 0) →
      inv (cup ((GeneralLinearGroup.map q).comp P) χ ι
        (frobeniusClass u (slConj (GeneralLinearGroup.map q g) D)) η) = 0

theorem PrimeInput.atPrime {i : n} (h : PrimeInput K E P δ π v z q χ η i)
    (hη : DualCrossed ((GeneralLinearGroup.map q).comp P) χ η) :
    AtPrime P δ π v z q η i := by
  obtain ⟨ι,τ,φ,g,u,inv,⟨hk⟩,_,_,hc,hg,hτ,hδ,hφ,hgen,hinv⟩ := h
  refine ⟨ι τ,g,hg,hτ,hδ,fun D hd => ?_⟩
  have ha : ∃ a, (g⁻¹ * P (ι τ) * g).val = diagonal a := by
    rw [hτ,show g⁻¹ * (g * marker i v * g⁻¹) * g = marker i v by group]
    exact ⟨_,rfl⟩
  exact (fixed_frobenius_pairing hk hc hη _ (fun x =>
    stable_on_pair q _ _ g ha hφ D hd (hgen x))).symm.trans (hinv D hd)

#print axioms fixed_frobenius_pairing
#print axioms PrimeInput.atPrime
end NewProof.Diagonal
