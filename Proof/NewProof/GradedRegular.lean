module

public import NewProof.GradedRegularHigh
public import NewProof.GradedRegularLow
public import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The regular Frobenius lemma. One base diagonal works for every Q.
For each Q the resulting single diagonal works for every precision L. -/
noncomputable section
namespace NewProof.Graded
open IsDiscreteValuationRing
variable {R ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {π : R} {s e : ℕ} {p : ℕ} [Fact p.Prime]

def RegularAt [Fintype ι] (π : R) (s e : ℕ) (i j : ι) (Q : R) (x : ι → Rˣ) : Prop :=
  (∏ a, x a) = 1 ∧
  (x i : R) = Q * (x j : R) ∧
  (∀ a b, a ≠ b → addVal R ((x a : R) - (x b : R)) = s) ∧
  (∀ a, π ^ (s-e) ∣ (x a : R) - 1)

def RegularFamily [Fintype ι] (f : ℤ_[p] →+* R) (π : R) (s e : ℕ)
    (i j : ι) (Q₀ : ℤ_[p]) : Prop :=
  ∃ x₀ : ι → Rˣ, RegularAt π s e i j (f Q₀) x₀ ∧
    ∀ Q : ℤ_[p], (s : ℕ∞) < addVal R (f Q - f Q₀) →
      ∃ x : ι → Rˣ, RegularAt π s e i j (f Q) x ∧
        ∀ L : ℕ, s < L → π ^ L ∣ f Q - f Q₀ → ∀ a, π ^ (L-e) ∣ (x a : R) - (x₀ a : R)

theorem next_dvd (hπ : Irreducible π) {x : R} (h : (s : ℕ∞) < addVal R x) :
    π^(s+1) ∣ x := by
  rw [← addVal_le_iff_dvd,hπ.addVal_pow,ENat.natCast_add,Nat.cast_one]
  exact (ENat.add_one_le_iff (ENat.top_ne_natCast s).symm).mpr h

theorem regular_same_gap (hπ : Irreducible π) {x y : R} (hx : addVal R x = s)
    (h : π^(s+1) ∣ y-x) : addVal R y = s := by
  rw [← addVal_le_iff_dvd,hπ.addVal_pow] at h
  have hlt : addVal R x < addVal R (y-x) := by
    rw [hx]; exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self s)).trans_le h
  have h' := (addVal R).map_add_eq_of_lt_left hlt
  rw [add_sub_cancel] at h'
  exact h'.trans hx

theorem unit_of_positive_gap {a : R} (hs : 0 < s) (h : addVal R (a-1) = s) : IsUnit a := by
  have hlt : addVal R 1 < addVal R (a-1) := by
    rw [addVal_one,h]; exact_mod_cast hs
  have he := (addVal R).map_add_eq_of_lt_left hlt
  rw [add_sub_cancel,addVal_one] at he
  exact addVal_eq_zero_iff.mp he

theorem regular_high [Fintype (IsLocalRing.ResidueField R)] {n : ℕ}
    (hn : 3 ≤ n) (hcard : n ^ 2 < Fintype.card (IsLocalRing.ResidueField R))
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : ℤ_[p] →+* R) (hπ : Irreducible π) (hs : 0 < s) {Q₀ : ℤ_[p]}
    (hgap : addVal R (f Q₀-1) = s) : RegularFamily f π s e i j Q₀ := by
  have hnz : f Q₀ - 1 ≠ 0 := by
    intro h
    rw [h,addVal_zero] at hgap
    exact ENat.top_ne_natCast s hgap
  obtain ⟨d,u,hu⟩ := eq_unit_mul_pow_irreducible hnz hπ
  have hd : d = s := ENat.natCast_inj.mp ((addVal_def _ u hπ d hu).symm.trans hgap)
  have hbase : f Q₀ = 1+π^s*(u:R) := by
    rw [hd] at hu
    linear_combination (norm := ring_nf) hu
  obtain ⟨x₀,hdet,hratio,-,hdepth,hgaps⟩ :=
    exists_regular_diagonal_dvr_with_depth hn hcard hij hik hjk hπ hs u
  rw [← hbase] at hratio
  have hU₀ := unit_of_positive_gap hs hgap
  have he : x₀ i = hU₀.unit * x₀ j := Units.ext hratio
  refine ⟨x₀,⟨hdet,hratio,hgaps,fun a => (pow_dvd_pow π (Nat.sub_le s e)).trans (hdepth a)⟩,?_⟩
  intro Q hQ
  have hdvd := next_dvd hπ hQ
  have hQgap := regular_same_gap hπ (y:=f Q-1) hgap
    (by rw [sub_sub_sub_cancel_right]; exact hdvd)
  have hU := unit_of_positive_gap hs hQgap
  obtain ⟨x,hprod,hrat,-,hdiff⟩ := diagonal_norm_variation hij hik hjk x₀ hU₀.unit hU.unit he
  have hclose (a : Fin n) : π^(s+1) ∣ (x a : R)-(x₀ a : R) := by
    obtain ⟨b,hb⟩ := hdiff a
    rw [hb]
    exact dvd_mul_of_dvd_left hdvd b
  refine ⟨x,⟨hprod.trans hdet, congrArg Units.val hrat, ?_, ?_⟩, ?_⟩
  · intro a b hab
    apply regular_same_gap hπ (hgaps _ _ hab)
    rw [sub_sub_sub_comm]
    exact dvd_sub (hclose a) (hclose b)
  · intro a
    refine (pow_dvd_pow π (Nat.sub_le s e)).trans ?_
    have hm := dvd_add ((pow_dvd_pow π (Nat.le_succ s)).trans (hclose a)) (hdepth a)
    rwa [sub_add_sub_cancel] at hm
  · intro L _ hL a
    obtain ⟨b,hb⟩ := hdiff a
    rw [hb]
    exact (pow_dvd_pow π (Nat.sub_le L e)).trans (dvd_mul_of_dvd_left hL b)

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem regular_inverse_dvd {d : R} (a b : Rˣ) (h : d ∣ (a:R)-(b:R)) :
    d ∣ ((a⁻¹ : Rˣ):R)-((b⁻¹ : Rˣ):R) := by
  have he : ((a⁻¹ : Rˣ):R)-((b⁻¹ : Rˣ):R) =
      -((a⁻¹ : Rˣ):R)*((b⁻¹ : Rˣ):R)*((a:R)-(b:R)) := by
    have ha : ((a⁻¹ : Rˣ):R)*(a:R) = 1 := a.inv_val
    have hb : ((b⁻¹ : Rˣ):R)*(b:R) = 1 := b.inv_val
    linear_combination ((b⁻¹ : Rˣ):R)*ha-((a⁻¹ : Rˣ):R)*hb
  rw [he]
  exact dvd_mul_of_dvd_right h _

def pairDiagonal (a : Rˣ) (i : Fin 2) := if i = 0 then a else a⁻¹

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem pair_precision {d : R} {a b : Rˣ} (h : d ∣ (a:R)-(b:R)) (i : Fin 2) :
    d ∣ (pairDiagonal a i : R)-(pairDiagonal b i : R) := by
  unfold pairDiagonal
  split
  · exact h
  · exact regular_inverse_dvd _ _ h

theorem pair_regular {a : Rˣ} {Q : R} (hsq : (a:R)^2 = Q)
    (hgap : addVal R (Q-1) = s) (hd : π^(s-e) ∣ (a:R)-1) :
    RegularAt π s e (0:Fin 2) 1 Q (pairDiagonal a) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [Fin.prod_univ_two,pairDiagonal]
  · simp only [pairDiagonal,if_true,if_neg (show (1:Fin 2) ≠ 0 by decide)]
    rw [← hsq,pow_two,mul_assoc,show (a:R)*((a⁻¹ : Rˣ):R) = 1 from a.val_inv,mul_one]
  · have hg : addVal R ((a:R)-((a⁻¹ : Rˣ):R)) = s := by rw [rank_two_gap,hsq,hgap]
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hg
    · change addVal R (((a⁻¹ : Rˣ):R)-(a:R)) = _
      rw [← neg_sub,(addVal R).map_neg,hg]
    · exact (hij rfl).elim
  · intro i
    have h := pair_precision (b:=1) hd i
    simpa [pairDiagonal] using h

theorem regular_low (f : ℤ_[p] →+* R) (he : 0 < e)
    (hp : addVal R (f (p:ℤ_[p])) = e) (hπ : Irreducible π) (hs : e*3 ≤ s)
    {Q₀ : ℤ_[p]} (hgap : addVal R (f Q₀-1) = s) :
    RegularFamily f π s e (0:Fin 2) 1 Q₀ := by
  let branch (a : ℤ_[p]ˣ) := if p = 2 then (4 : ℤ_[p]) ∣ (a:ℤ_[p])-1
    else (p:ℤ_[p]) ∣ (a:ℤ_[p])-1
  let u (a : ℤ_[p]ˣ) := Units.map f.toMonoidHom a
  have existsRoot (Q : ℤ_[p]) (h : addVal R (f Q-1) = s) :
      ∃ a : ℤ_[p]ˣ, (a:ℤ_[p])^2 = Q ∧ branch a ∧
        RegularAt π s e (0:Fin 2) 1 (f Q) (pairDiagonal (u a)) := by
    have hd : (p:ℤ_[p])^3 ∣ Q-1 := by
      apply padic_cube_divides_of_image_depth f he hp
      rw [map_sub,map_one,h]
      exact ENat.natCast_le_natCast.mpr hs
    obtain ⟨a,ha,hu,hb,-⟩ := padic_square_root_branch hd
    have hsq : (u hu.unit:R)^2 = f Q := by
      change (f a)^2 = f Q
      rw [← map_pow,ha]
    have h1 : branch 1 := by simp [branch]
    have hprec : π^s ∣ f ((hu.unit:ℤ_[p])^2) - f (((1:ℤ_[p]ˣ):ℤ_[p])^2) := by
      rw [hu.unit_spec,ha,Units.val_one,one_pow,map_one,← addVal_le_iff_dvd,hπ.addVal_pow,h]
    have hn := padic_square_roots_precision f he hp hπ (m:=s-e) (by omega) 1 hu.unit h1 hb hprec
    rw [Units.val_one,map_one] at hn
    exact ⟨hu.unit,ha,hb,pair_regular hsq h hn⟩
  obtain ⟨a₀,ha₀,hb₀,hr₀⟩ := existsRoot Q₀ hgap
  refine ⟨pairDiagonal (u a₀),hr₀,?_⟩
  intro Q hQ
  have hQgap := regular_same_gap hπ (y:=f Q-1) hgap
    (by rw [sub_sub_sub_cancel_right]; exact next_dvd hπ hQ)
  obtain ⟨a,ha,hb,hr⟩ := existsRoot Q hQgap
  refine ⟨pairDiagonal (u a),hr,?_⟩
  intro L hL hd
  apply pair_precision
  apply padic_square_roots_precision f he hp hπ (L:=L) (by omega) a₀ a hb₀ hb
  rw [ha,ha₀]; exact hd

/-- The prescribed base norm has the required valuation in the coefficient DVR. -/
theorem base_norm_gap (f : ℤ_[p] →+* R) (hp : addVal R (f (p:ℤ_[p])) = e) (hdiv : e ∣ s) :
    addVal R (f (1+(p:ℤ_[p])^(s/e))-1) = s := by
  rw [map_add,map_one,map_pow,add_sub_cancel_left,addVal_pow,hp,nsmul_eq_mul,
    ← ENat.natCast_mul,Nat.div_mul_cancel hdiv]

/-- Both rank branches with exactly the requested precision and fixed base
diagonal. Values of Q are allowed in all of ℤₚ subject to the gap condition. -/
theorem regular_frobenius [Fintype (IsLocalRing.ResidueField R)]
    {n : ℕ} (hn : 2 ≤ n) (hcard : n^2 < Fintype.card (IsLocalRing.ResidueField R))
    (f : ℤ_[p] →+* R) (he : 0 < e) (hp : addVal R (f (p:ℤ_[p])) = e)
    (hπ : Irreducible π) (hs : 4*e ≤ s) (hdiv : e ∣ s) :
    RegularFamily f π s e (⟨0,by omega⟩:Fin n) ⟨1,by omega⟩ (1+(p:ℤ_[p])^(s/e)) := by
  have hg := base_norm_gap f hp hdiv
  by_cases h : n = 2
  · subst n
    exact regular_low f he hp hπ (by omega) hg
  · exact regular_high (k:=⟨2,by omega⟩) (by omega) hcard (by simp) (by simp) (by simp)
      f hπ (by omega) hg

end NewProof.Graded
