module

public import GlobalProof.FrobFamilyBounds
public import NewProof.MixedNorm

@[expose] public section


/-!
# The matrix conditions for the geometric progression

This is the interval counterpart of MixedNorm. The equal-gap property
is unnecessary both for replacing the auxiliary norms and for the
congruence used when choosing temporary ramification.
-/
noncomputable section
namespace GlobalProof.FF.TameBounds
open NewProof Matrix NewProof.Graded NewProof.Mixed
set_option maxRecDepth 11000
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 190000

open Graded Matrix IsDiscreteValuationRing
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {I : Ideal R} {a n w : ℕ} {i j : ι}

variable [IsDomain R] [IsDiscreteValuationRing R] {π : R}
variable {p s e L q : ℕ} [Fact p.Prime] {f : ℤ_[p] →+* R} {Q₀ : ℤ_[p]}
variable {t : ℤ_[p] → SpecialLinearGroup ι R}


def DiagonalAt (π : R) (s e : ℕ) (i j : ι) (Q : R) (x : ι → Rˣ) : Prop :=
  (∏ a, x a) = 1 ∧
  (x i : R) = Q * (x j : R) ∧
  Separated s x ∧
  (∀ a, π ^ (s-e) ∣ (x a : R) - 1)

def Matrices (f : ℤ_[p] →+* R) (π : R) (s e : ℕ)
    (i j : ι) (Q₀ : ℤ_[p]) (t : ℤ_[p] → SpecialLinearGroup ι R) : Prop :=
  ∀ Q : ℤ_[p], (s : ℕ∞) < addVal R (f Q - f Q₀) →
    (∃ x : ι → Rˣ, (t Q).val = diagonal (fun a => (x a : R)) ∧
      DiagonalAt π s e i j (f Q) x) ∧
    Deep (Ideal.span {π}) (s-e) ((t Q).val-1) ∧
    ∀ L : ℕ, s < L → π^L ∣ f Q - f Q₀ →
      Deep (Ideal.span {π}) (L-e) ((t Q).val-(t Q₀).val)

theorem Matrices.base (h : Matrices f π s e i j Q₀ t)
    (hw : w ≤ s-e) (U : GL ι R) :
    frame U (t Q₀) ∈ gamma (Ideal.span {π}) w := by
  have he : (s : ℕ∞) < addVal R (f Q₀ - f Q₀) := by rw [sub_self,addVal_zero]; simp
  exact frame_gamma U ((h _ he).2.1.weaken hw)

theorem Matrices.replacement (h : Matrices f π s e i j Q₀ t)
    (hπ : Irreducible π) (hij : i ≠ j) (U : GL ι R) (y : R) (hsL : s < L)
    (hn : n+e ≤ L) (hq : π^L ∣ (q:R) - f Q₀) :
    (s : ℕ∞) < addVal R ((q:R)-f Q₀) ∧
    GeneralLinearGroup.map (proj (Ideal.span {π}) n) (frame U (t (q:ℤ_[p]))) =
      GeneralLinearGroup.map (proj (Ideal.span {π}) n) (frame U (t Q₀)) ∧
    frame U (t (q:ℤ_[p])) * frame U (SpecialLinearGroup.transvection hij y) *
      (frame U (t (q:ℤ_[p])))⁻¹ = (frame U (SpecialLinearGroup.transvection hij y))^q := by
  have hq' := addVal_le_iff_dvd.mpr hq
  rw [hπ.addVal_pow] at hq'
  have hs := (ENat.natCast_lt_natCast.mpr hsL).trans_le hq'
  obtain ⟨⟨x,hx,hr⟩,_,hl⟩ := h (q:ℤ_[p]) (by rw [map_natCast]; exact hs)
  refine ⟨hs,frame_red U ((hl L hsL (by rw [map_natCast]; exact hq)).weaken (by omega)),?_⟩
  apply frame_relation
  have he : t (q:ℤ_[p]) = diagonalSL x hr.1 := Subtype.ext hx
  have hv := hr.2.1
  rw [map_natCast] at hv
  rw [he]
  exact tame_diagonal hr.1 hv hij y


open FrobFamily in
theorem lemma_8_1_matrices [CharZero R] (hn : 2 ≤ n)
    (f : ℤ_[p] →+* R) (he : 0 < e) (hp : addVal R (f (p:ℤ_[p])) = e)
    (hπ : Irreducible π) (hs : 4*e ≤ s) (hd : e ∣ s) :
    Matrices f π s e (⟨0,by omega⟩:Fin n) ⟨1,by omega⟩ (baseNorm p s e) (FrobFamily.t n f) := by
  intro Q hQ
  obtain ⟨_,h,_,hm,rat,_,near,prec⟩ := lemma_8_1 hn f he hp hπ hs hd Q hQ
  have h0 := base_norm_gap f hp hd
  have h1 := regular_same_gap hπ (y:=f Q-1) h0
    (by rw [sub_sub_sub_cancel_right]; exact next_dvd hπ hQ)
  have hv : π^(s-e) ∣ (imageRoot f Q:R) - ((1:Rˣ):R) :=
    root_deep f he hp hπ hs h1 h.1
  refine ⟨⟨entry (imageRoot f Q),hm,determinant n _,rat,
    separated hn f he hp hπ hs hd Q hQ,?_⟩,near,prec⟩
  intro a
  simpa only [entry,one_zpow,Units.val_one] using entry_precision hv a

#print axioms Matrices.base
#print axioms Matrices.replacement
#print axioms lemma_8_1_matrices
end GlobalProof.FF.TameBounds
end
