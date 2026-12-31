module

public import Unconditional.ShapiroTwo
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow

@[expose] public section

noncomputable section
namespace GlobalProof.FF.Shapiro
open NewProof.Selmer GlobalProof.FF.GlobalLong GlobalProof.FF.EulerGrowth
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 90000

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]


set_option backward.isDefEq.respectTransparency false

def trivial (H : Type) [Group H] [TopologicalSpace H] (n : ℕ) : Action ℤ H where
  M := ModuleCat.of ℤ (ZMod n)
  act := 1
  lc x := IsLocallyConstant.const x

theorem trivial_apply (n : ℕ) (g : H) (x : (trivial H n).M) :
    (trivial H n).act g x = x := rfl

theorem trivial_card (H : Type) [Group H] [TopologicalSpace H] (p : ℕ) [NeZero p] :
    Nat.card (trivial H p).M = p := by
  change Nat.card (ZMod p) = p
  rw [Nat.card_eq_fintype_card,ZMod.card]

theorem trivial_kill (H : Type) [Group H] [TopologicalSpace H] (n : ℕ) :
    ∀ x : (trivial H n).M, n • x = 0 := by
  change ∀ x : ZMod n, n • x = 0
  intro x
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

section
variable {M : Type} [AddCommGroup M] {p : ℕ}

def cyclicMap (x : M) (h : p • x = 0) : ZMod p →+ M :=
  (ZMod.lift p ⟨zmultiplesHom M x,by
    change (p:ℤ) • x = 0
    rw [natCast_zsmul,h]⟩)

theorem cyclic_eval [NeZero p] (x : M) (h : p • x = 0) (a : ZMod p) :
    cyclicMap x h a = a.val • x := by
  have e (i : ℕ) : cyclicMap x h (i : ZMod p) = i • x := by
    rw [← Int.cast_natCast]
    rw [cyclicMap,ZMod.lift_coe]
    exact natCast_zsmul x i
  exact (congrArg (cyclicMap x h) (ZMod.natCast_zmod_val a)).symm.trans (e _)

theorem cyclic_inj [Fact p.Prime] (x : M) (h : p • x = 0) (hx : x ≠ 0) :
    Function.Injective (cyclicMap x h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  rw [cyclic_eval] at ha
  have hdiv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha
  rw [addOrderOf_eq_prime h hx] at hdiv
  exact (ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt _))

theorem element_order {j : ℕ} {x : M} (hn : x ≠ 0) (hk : p^j • x = 0) :
    ∃ i : ℕ, p^i • x ≠ 0 ∧ p • (p^i • x) = 0 := by
  induction j with
  | zero => simp [hn] at hk
  | succ j ih =>
    by_cases h : p^j • x = 0
    · exact ih h
    exact ⟨j,h,by rw [← mul_smul,← pow_succ',hk]⟩
end

def PAction (p : ℕ) (A : Action ℤ H) : Prop := ∀ g : H, ∃ n : ℕ, A.act (g^(p^n)) = 1

variable {p j : ℕ} [Fact p.Prime] (A : Action ℤ H)

theorem fixed_element [Finite A.M] [Nontrivial A.M]
    (kill : ∀ x : A.M, p^j • x = 0) (hp : PAction p A) :
    ∃ x : A.M, x ≠ 0 ∧ p • x = 0 ∧ ∀ g, A.act g x = x := by
  obtain ⟨t,ht⟩ := exists_ne (0 : A.M)
  obtain ⟨a,ha,ka⟩ := element_order ht (kill t)
  have hd : p ∣ Nat.card A.M := by
    rw [← addOrderOf_eq_prime ka ha]
    exact addOrderOf_dvd_natCard _
  have hq : IsPGroup p A.act.range := by
    rintro ⟨_,g,rfl⟩
    obtain ⟨n,hn⟩ := hp g
    exact ⟨n,Subtype.ext ((map_pow A.act g (p^n)).symm.trans hn)⟩
  letI : MulAction A.act.range A.M := {
    smul g x := g.val x
    one_smul _ := rfl
    mul_smul _ _ _ := rfl }
  have zero : (0 : A.M) ∈ MulAction.fixedPoints A.act.range A.M :=
    fun g => map_zero g.val
  obtain ⟨b,hb,nb⟩ := hq.exists_fixed_point_of_prime_dvd_card_of_fixed_point A.M hd zero
  obtain ⟨i,ni,ki⟩ := element_order nb.symm (kill b)
  refine ⟨_,ni,ki,fun g => ?_⟩
  have he : A.act g b = b := hb ⟨_,g,rfl⟩
  rw [map_nsmul,he]

def asLinear {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [iM : Module ℤ M] [iN : Module ℤ N] (f : M →+ N) : M →ₗ[ℤ] N where
  toFun := f
  map_add' := f.map_add
  map_smul' n x := by
    have a := @Int.cast_smul_eq_zsmul ℤ M _ _ iM n x
    have b := @Int.cast_smul_eq_zsmul ℤ N _ _ iN n (f x)
    rw [Int.cast_id] at a b
    exact (congrArg f a).trans ((map_zsmul f n x).trans b.symm)

theorem fixed_submodule [Finite A.M] [Nontrivial A.M] (kill : ∀ x : A.M, p^j • x = 0)
    (hp : PAction p A) :
    ∃ i : (trivial H p).Hom A, Function.Injective i.map := by
  obtain ⟨x,hx,hk,hf⟩ := fixed_element A kill hp
  refine ⟨⟨asLinear (M:=(trivial H p).M) (N:=A.M) (cyclicMap x hk),?_⟩,cyclic_inj x hk hx⟩
  intro g a
  change cyclicMap x hk a = A.act g (cyclicMap x hk a)
  rw [cyclic_eval,map_nsmul,hf]

#print axioms fixed_submodule
end GlobalProof.FF.Shapiro
end
