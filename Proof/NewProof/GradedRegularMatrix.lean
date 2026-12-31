module

public import NewProof.GradedRegular
public import NewProof.GradedBasic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Matrix-valued form of the regular diagonal construction and its tame relation. -/
noncomputable section
namespace NewProof.Graded
open Matrix IsDiscreteValuationRing
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {i j : ι} {π : R}

def diagonalSL (x : ι → Rˣ) (h : (∏ a, x a) = 1) : SpecialLinearGroup ι R :=
  ⟨diagonal (fun a => (x a : R)), by
    rw [det_diagonal]
    change (∏ a, Units.coeHom R (x a)) = 1
    rw [← map_prod,h,map_one]⟩

omit [Fintype ι] in
theorem diagonal_deep {x y : ι → R} {d : ℕ} (h : ∀ a, π^d ∣ x a - y a) :
    Deep (Ideal.span {π}) d (diagonal x - diagonal y) := by
  intro a b
  rw [Matrix.sub_apply,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  by_cases hab : a = b
  · subst b
    rw [diagonal_apply_eq,diagonal_apply_eq]
    exact h a
  · rw [diagonal_apply_ne _ hab,diagonal_apply_ne _ hab,sub_self]
    exact dvd_zero _

theorem transvection_natural_power (hij : i ≠ j) (y : R) (q : ℕ) :
    transvection i j y ^ q = transvection i j ((q:R)*y) := by
  induction q with
  | zero => simp [transvection]
  | succ q ih =>
    rw [pow_succ,ih,transvection_mul_transvection_same _ _ hij,Nat.cast_succ,add_mul,one_mul]

theorem diagonal_transvection {x : ι → R} {Q : R} (hr : x i = Q*x j) (y : R) :
    diagonal x * transvection i j y = transvection i j (Q*y) * diagonal x := by
  rw [transvection,transvection,mul_add,add_mul,mul_one,one_mul]
  congr 1
  ext a b
  rw [diagonal_mul,mul_diagonal]
  by_cases hab : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := hab
    rw [single_apply_same,single_apply_same,hr]; ring
  · rw [single_apply_of_ne _ _ _ _ _ hab,single_apply_of_ne _ _ _ _ _ hab,mul_zero,zero_mul]

theorem tame_diagonal {x : ι → Rˣ} (hd : (∏ a,x a) = 1) {q : ℕ}
    (hr : (x i : R) = (q:R)*(x j:R)) (hij : i ≠ j) (y : R) :
    let F := SpecialLinearGroup.toGL (diagonalSL x hd)
    let T := SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij y)
    F*T*F⁻¹ = T^q := by
  intro F T
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,show (T^q).val = T.val^q from map_pow (Units.coeHom _) T q]
  change diagonal (fun a => (x a:R)) * transvection i j y =
    transvection i j y ^ q * diagonal (fun a => (x a:R))
  rw [transvection_natural_power hij]
  exact diagonal_transvection (x:=fun a => (x a:R)) (i:=i) (j:=j) hr y

variable [IsDomain R] [IsDiscreteValuationRing R]
variable {s e : ℕ} {p : ℕ} [Fact p.Prime] {f : ℤ_[p] →+* R} {Q₀ : ℤ_[p]}

/-- A single function Q ↦ t_Q into SL, with exact diagonal entries, ratio,
gaps, and both matrix congruences. Values outside the indicated neighborhood
are immaterial and can be taken to be the base diagonal. -/
theorem RegularFamily.matrices (h : RegularFamily f π s e i j Q₀) :
    ∃ t : ℤ_[p] → SpecialLinearGroup ι R,
      ∀ Q : ℤ_[p], (s : ℕ∞) < addVal R (f Q - f Q₀) →
        (∃ x : ι → Rˣ, (t Q).val = diagonal (fun a => (x a : R)) ∧
          RegularAt π s e i j (f Q) x) ∧
        Deep (Ideal.span {π}) (s-e) ((t Q).val-1) ∧
        ∀ L : ℕ, s < L → π^L ∣ f Q - f Q₀ →
          Deep (Ideal.span {π}) (L-e) ((t Q).val-(t Q₀).val) := by
  classical
  obtain ⟨x₀,h₀,hQ⟩ := h
  let Near := fun Q => (s : ℕ∞) < addVal R (f Q - f Q₀)
  have chooseX (Q : ℤ_[p]) : ∃ x : ι → Rˣ, (∏ a,x a) = 1 ∧ (Q = Q₀ → x = x₀) ∧
      (Near Q → RegularAt π s e i j (f Q) x ∧
        ∀ L : ℕ, s < L → π^L ∣ f Q - f Q₀ → ∀ a, π^(L-e) ∣ (x a:R)-(x₀ a:R)) := by
    by_cases he : Q = Q₀
    · subst Q
      exact ⟨x₀,h₀.1,fun _ => rfl, fun _ => ⟨h₀,by simp⟩⟩
    by_cases hn : Near Q
    · obtain ⟨x,hr,hp⟩ := hQ Q hn
      exact ⟨x,hr.1,fun h => (he h).elim,fun _ => ⟨hr,hp⟩⟩
    · exact ⟨x₀,h₀.1,fun _ => rfl,fun h => (hn h).elim⟩
  choose x hx using chooseX
  refine ⟨fun Q => diagonalSL (x Q) (hx Q).1,?_⟩
  intro Q hn
  obtain ⟨hr,hL⟩ := (hx Q).2.2 hn
  refine ⟨⟨x Q,rfl,hr⟩,?_,?_⟩
  · change Deep _ _ (diagonal (fun a => (x Q a:R)) - 1)
    rw [← diagonal_one]
    exact diagonal_deep hr.2.2.2
  · intro L hs hd
    change Deep _ _ (diagonal (fun a => (x Q a:R)) - diagonal (fun a => (x Q₀ a:R)))
    rw [(hx Q₀).2.1 rfl]
    exact diagonal_deep (hL L hs hd)

end NewProof.Graded
