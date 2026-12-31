module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalTameFinite

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Normal forms in finite images of a primary tame presentation.
An assignment on the two generators descends if every equality of
positive normal words in one finite quotient is preserved. -/
noncomputable section
namespace NewProof.Local.TameWords

variable {E G U : Type} [Group E] [Group G] [Group U] {F T : E} {q : ℕ}

theorem conjugate (rel : F*T*F⁻¹ = T^q) (a : ℕ) :
    F^a*T*(F^a)⁻¹ = T^(q^a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : MulAut.conj F (T^(q^a)) = T^(q^(a+1)) := by
      rw [map_pow,MulAut.conj_apply,rel,← pow_mul,← pow_succ']
    rw [pow_succ',mul_inv_rev,mul_assoc F,← mul_assoc,← mul_assoc]
    rw [mul_assoc F (F^a) T,mul_assoc F _ (F^a)⁻¹,ih]
    exact h

theorem move (rel : F*T*F⁻¹ = T^q) (a b : ℕ) :
    F^a * T^b = T^(q^a*b) * F^a := by
  apply mul_inv_eq_iff_eq_mul.mp
  change MulAut.conj (F^a) (T^b) = _
  rw [map_pow,MulAut.conj_apply,conjugate rel,← pow_mul]

theorem move_int (rel : F*T*F⁻¹ = T^q) (a : ℕ) (b : ℤ) :
    F^a * T^b = T^((q^a : ℕ)*b) * F^a := by
  apply mul_inv_eq_iff_eq_mul.mp
  change MulAut.conj (F^a) (T^b) = _
  rw [map_zpow,MulAut.conj_apply,conjugate rel,zpow_mul,zpow_natCast]

theorem product (rel : F*T*F⁻¹ = T^q) (m n x y : ℕ) :
    T^m*F^n*(T^x*F^y) = T^(m+q^n*x)*F^(n+y) := by
  rw [← mul_assoc,mul_assoc _ (F^n),move rel,pow_add,pow_add]
  simp only [mul_assoc]

theorem shifted_relation (rel : F*T*F⁻¹ = T^q) (b : ℤ) (a d : ℕ) :
    (T^b*F^a)*T^d*(T^b*F^a)⁻¹ = (T^d)^(q^a) := by
  rw [mul_inv_rev,mul_assoc (T^b) (F^a) _,move rel,Nat.mul_comm (q^a) d,pow_mul]
  simp only [mul_assoc,mul_inv_cancel_left]
  have h := ((Commute.refl T).zpow_left b).pow_right d
  rw [← mul_assoc,(h.pow_right (q^a)).eq,mul_inv_cancel_right]

def positive (rel : F*T*F⁻¹ = T^q) : Submonoid E where
  carrier := {x | ∃ m n : ℕ, x = T^m * F^n}
  one_mem' := ⟨0,0,by simp⟩
  mul_mem' := by
    rintro x y ⟨m,n,rfl⟩ ⟨i,j,rfl⟩
    exact ⟨_,_,product rel m n i j⟩

def subgroup [Finite E] (rel : F*T*F⁻¹ = T^q) : Subgroup E where
  __ := positive rel
  inv_mem' := by
    intro x hx
    have h : x^(orderOf x-1) * x = 1 := by
      rw [← pow_succ,Nat.sub_add_cancel (orderOf_pos x),pow_orderOf_eq_one]
    rw [← eq_inv_of_mul_eq_one_left h]
    exact (positive rel).pow_mem hx _

variable [TopologicalSpace G] [IsTopologicalGroup G] {P : Subgroup G} {φ τ : G}

theorem cover [Finite E] (dense :
    (Subgroup.closure (insert φ (insert τ (P:Set G)))).topologicalClosure = ⊤)
    (A : G →* E) (ha : IsLocallyConstant A) (hp : P ≤ A.ker)
    (rel : A φ * A τ * (A φ)⁻¹ = A τ ^ q) :
    ∀ g, ∃ m n : ℕ, A g = (A τ)^m * (A φ)^n := by
  let L := (subgroup rel).comap A
  have h : Subgroup.closure (insert φ (insert τ (P:Set G))) ≤ L := by
    rw [Subgroup.closure_le]
    rintro g (rfl|rfl|hg)
    · exact ⟨0,1,by simp⟩
    · exact ⟨1,0,by simp⟩
    · exact ⟨0,0,by simp [show A g = 1 from hp hg]⟩
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  have hc : IsClosed (L : Set G) := (isClosed_discrete (subgroup rel : Set E)).preimage ha.continuous
  have ht := Subgroup.topologicalClosure_minimal _ h hc
  rw [dense] at ht
  exact fun g => ht (Subgroup.mem_top g)

theorem transfer [Finite E] (dense :
    (Subgroup.closure (insert φ (insert τ (P:Set G)))).topologicalClosure = ⊤)
    (A : G →* E) (ha : IsLocallyConstant A) (hp : P ≤ A.ker)
    (rel : A φ * A τ * (A φ)⁻¹ = A τ ^ q) (V S : U) (hv : V*S*V⁻¹ = S^q)
    (h : ∀ a b c d : ℕ, (A τ)^a*(A φ)^b = (A τ)^c*(A φ)^d → S^a*V^b = S^c*V^d) :
    ∃ B : G →* U, IsLocallyConstant B ∧ P ≤ B.ker ∧ B φ = V ∧ B τ = S := by
  choose m n hm using cover dense A ha hp rel
  let f (x : G) := S^(m x) * V^(n x)
  have hf (x : G) (a b : ℕ) (hx : A x = (A τ)^a*(A φ)^b) : f x = S^a*V^b :=
    h _ _ _ _ ((hm x).symm.trans hx)
  have hzero (x : G) (hx : A x = 1) : f x = 1 := by
    simpa using hf x 0 0 (by simpa using hx)
  let B : G →* U := {
    toFun := f
    map_one' := hzero 1 (map_one _)
    map_mul' x y := by
      unfold f
      rw [product hv]
      exact hf _ _ _ (by rw [map_mul,hm x,hm y,product rel]) }
  refine ⟨B,?_,fun x hx => hzero x (hp hx),?_,?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [ha.eventually_eq x] with y hy
    exact hf y _ _ (hy.trans (hm x))
  · change f φ = V
    simpa using hf φ 0 1 (by simp)
  · change f τ = S
    simpa using hf τ 1 0 (by simp)

end NewProof.Local.TameWords
