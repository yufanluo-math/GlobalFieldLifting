module

public import NewProof.GradedRegularMatrix
public import NewProof.MixedTame

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Prescribing and changing the norm in a framed regular diagonal. -/
noncomputable section
namespace NewProof.Mixed
open Graded Matrix IsDiscreteValuationRing
variable {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
variable {I : Ideal R} {a n w : ℕ} {i j : ι}

abbrev frame (U : GL ι R) (A : SpecialLinearGroup ι R) : GL ι R :=
  U * SpecialLinearGroup.toGL A * U⁻¹

theorem frame_det (U : GL ι R) (A : SpecialLinearGroup ι R) :
    GeneralLinearGroup.det (frame U A) = 1 := by
  have hd : GeneralLinearGroup.det (SpecialLinearGroup.toGL A) = 1 := Units.ext A.property
  rw [frame,map_mul,map_mul,map_inv,hd,mul_one,mul_inv_cancel]

theorem frame_relation (U : GL ι R) (F T : SpecialLinearGroup ι R) {q : ℕ}
    (h : SpecialLinearGroup.toGL F * SpecialLinearGroup.toGL T *
      (SpecialLinearGroup.toGL F)⁻¹ = (SpecialLinearGroup.toGL T)^q) :
    frame U F * frame U T * (frame U F)⁻¹ = (frame U T)^q := by
  have he := congrArg (MulAut.conj U) h
  rw [map_mul,map_mul,map_inv,map_pow] at he
  exact he

theorem frame_gamma (U : GL ι R) {A : SpecialLinearGroup ι R} (ha : Deep I a (A.val-1)) :
    frame U A ∈ gamma I a :=
  gamma_conj U (mem_gamma.mpr ⟨ha,Units.ext A.property⟩)

theorem map_gamma {A : GL ι R} (ha : A ∈ gamma I a) (n : ℕ) :
    GeneralLinearGroup.map (proj I n) A ∈ gamma (layerIdeal I n) a := by
  obtain ⟨he,hd⟩ := mem_gamma.mp ha
  apply mem_gamma.mpr
  refine ⟨?_,by rw [GeneralLinearGroup.map_det,hd,map_one]⟩
  change Deep _ _ ((proj I n).mapMatrix A.val - 1)
  rw [← map_one (proj I n).mapMatrix,← map_sub]
  intro i j
  rw [layerIdeal,← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ (he i j)

theorem frame_red (U : GL ι R) {A C : SpecialLinearGroup ι R} (h : Deep I n (A.val-C.val)) :
    GeneralLinearGroup.map (proj I n) (frame U A) =
      GeneralLinearGroup.map (proj I n) (frame U C) := by
  have he : GeneralLinearGroup.map (proj I n) (SpecialLinearGroup.toGL A) =
      GeneralLinearGroup.map (proj I n) (SpecialLinearGroup.toGL C) :=
    Units.ext (Matrix.ext fun i j => Ideal.Quotient.eq.mpr (h i j))
  rw [frame,frame,map_mul,map_mul,map_mul,map_mul,he]

theorem transvection_gamma (U : GL ι R) (hij : i ≠ j) {y : R} (hy : y ∈ I^a) :
    frame U (SpecialLinearGroup.transvection hij y) ∈ gamma I a := by
  apply frame_gamma
  change Deep I a (transvection i j y - 1)
  rw [transvection,add_sub_cancel_left]
  exact Deep.single _ _ hy

variable [IsDomain R] [IsDiscreteValuationRing R] {π : R}
variable {p s e L q : ℕ} [Fact p.Prime] {f : ℤ_[p] →+* R} {Q₀ : ℤ_[p]}
variable {t : ℤ_[p] → SpecialLinearGroup ι R}

/-- The matrix family furnished by the regular Frobenius lemma. -/
def RegularMatrices (f : ℤ_[p] →+* R) (π : R) (s e : ℕ)
    (i j : ι) (Q₀ : ℤ_[p]) (t : ℤ_[p] → SpecialLinearGroup ι R) : Prop :=
  ∀ Q : ℤ_[p], (s : ℕ∞) < addVal R (f Q - f Q₀) →
    (∃ x : ι → Rˣ, (t Q).val = diagonal (fun a => (x a : R)) ∧
      RegularAt π s e i j (f Q) x) ∧
    Deep (Ideal.span {π}) (s-e) ((t Q).val-1) ∧
    ∀ L : ℕ, s < L → π^L ∣ f Q - f Q₀ →
      Deep (Ideal.span {π}) (L-e) ((t Q).val-(t Q₀).val)

theorem matrices_exist (h : RegularFamily f π s e i j Q₀) :
    ∃ t : ℤ_[p] → SpecialLinearGroup ι R, RegularMatrices f π s e i j Q₀ t := h.matrices

theorem valuation_mem (hπ : Irreducible π) (x : R) :
    x ∈ (Ideal.span {π})^a ↔ (a : ℕ∞) ≤ addVal R x := by
  rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,← addVal_le_iff_dvd,hπ.addVal_pow]

theorem RegularMatrices.base (h : RegularMatrices f π s e i j Q₀ t)
    (hw : w ≤ s-e) (U : GL ι R) :
    frame U (t Q₀) ∈ gamma (Ideal.span {π}) w := by
  have he : (s : ℕ∞) < addVal R (f Q₀ - f Q₀) := by rw [sub_self,addVal_zero]; simp
  exact frame_gamma U ((h _ he).2.1.weaken hw)

theorem RegularMatrices.replacement (h : RegularMatrices f π s e i j Q₀ t)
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

end NewProof.Mixed
