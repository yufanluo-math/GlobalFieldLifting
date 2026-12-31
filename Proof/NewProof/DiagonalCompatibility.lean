module

public import NewProof.DiagonalTangent
public import DepthControlledDiagonalPair
public import Mathlib.Tactic.Group

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Compatibility of root coefficients, including opposite roots
-/
noncomputable section
namespace NewProof.Diagonal
open Matrix LiftingAudit.DepthControlledDiagonalPair

variable {n G R F : Type*} [DecidableEq n] [Fintype n] [Group G] [CommRing R] [Field F]
    {σ : G →* GL n F} {r : R →+* F} {t d : R} {f : G → Matrix n n F}
    {c : n → n → F} {i j k : n}

namespace RootLattice
variable (M : RootLattice σ r t)

theorem chain (hf : Crossed σ f) (hd : r d ≠ 0) (hp : M.Pure f c d)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) : c i k = c i j + c j k := by
  let x := r (t*d)
  let a := M.u i j d
  let b := M.u j k d
  let z := M.u i k (d*(t*d))
  let U := single i j (c i j * x)
  let V := single j k (c j k * x)
  let W := single i k (c i k * (x*x))
  have hh : r (t*(d*(t*d))) = x*x := by rw [← mul_assoc, map_mul]
  have hx : x ≠ 0 := by unfold x; rw [map_mul]; exact mul_ne_zero M.nz hd
  have ha : (σ a).val = transvection i j x := M.mat _ _ hij d
  have hb : (σ b).val = transvection j k x := M.mat _ _ hjk d
  have hz : (σ z).val = transvection i k (x*x) := (M.mat i k hik _).trans (by rw [hh])
  have fa : Congr (f a) U := by simpa only [mul_one] using hp i j hij 1
  have fb : Congr (f b) V := by simpa only [mul_one] using hp j k hjk 1
  have fz : Congr (f z) W := by simpa only [hh] using hp i k hik (t*d)
  have hU : ad (σ a) U = U := ad_fix_single ha hij.symm hij.symm _
  have hW : ad (σ a) W = W := ad_fix_single ha hij.symm hik.symm _
  have faz : Congr (f (a*z)) (U+W) := by
    have he := (hf a z).trans (fa.add (fz.ad_apply (σ a)))
    rw [hW] at he
    exact he
  have hfix : ad (σ (a*z)) (U+W) = U+W := by
    have h₁ : ad (σ z) U = U := ad_fix_single hz hik.symm hij.symm _
    have h₂ : ad (σ z) W = W := ad_fix_single hz hik.symm hik.symm _
    rw [map_mul, ad_mul, ad_add, h₁, h₂, ad_add, hU, hW]
  have lhs := product_formula hf fa fb (ad_fix_single hb hjk.symm hjk.symm _)
  have rhs := product_formula hf fb faz hfix
  rw [← chain_product M.inj hij hik ha hb hz] at rhs
  obtain ⟨q, hq⟩ := compare_products (lhs.symm.trans rhs)
  exact chain_entries hij hjk hik hx (by rw [map_mul, Units.val_mul, ha, hb]) hq

theorem opposite (hf : Crossed σ f) (hn : Normalized σ f)
    (hc : M.Slopes f c) (hd : r d ≠ 0) (hp : M.Pure f c d)
    (hu : ∀ z : R, IsUnit (1+t*z)) (hij : i ≠ j) : c i j + c j i = 0 := by
  let x := r (t*d)
  have hx : x ≠ 0 := by unfold x; rw [map_mul]; exact mul_ne_zero M.nz hd
  obtain ⟨D, hD⟩ := hu (d*(t*d))
  let E := Units.map r.toMonoidHom D
  let s : F := (E⁻¹ : Fˣ).val
  have hE : E.val = 1+x*x := by
    change r D.val = _
    rw [hD, map_add, map_one, ← mul_assoc, map_mul r (t*d)]
  have hs : (1+x*x)*s = 1 := by rw [← hE]; exact E.mul_inv
  let a := M.u i j d
  let b := M.u j i d
  let a' := M.u i j (d*D⁻¹.val)
  let b' := M.u j i (d*D⁻¹.val)
  have hh : r (t*(d*D⁻¹.val)) = x*s := by rw [← mul_assoc, map_mul]; rfl
  have ha : (σ a).val = transvection i j x := M.mat _ _ hij d
  have hb : (σ b).val = transvection j i x := M.mat _ _ hij.symm d
  have ha' : (σ a').val = transvection i j (x*s) := (M.mat i j hij _).trans (by rw [hh])
  have hb' : (σ b').val = transvection j i (x*s) := (M.mat j i hij.symm _).trans (by rw [hh])
  have fa : Congr (f a) (single i j (c i j*x)) := by simpa only [mul_one] using hp i j hij 1
  have fb : Congr (f b) (single j i (c j i*x)) := by simpa only [mul_one] using hp j i hij.symm 1
  have fa' : Congr (f a') (single i j (c i j*(x*s))) := by simpa only [hh] using hp i j hij D⁻¹.val
  have fb' : Congr (f b') (single j i (c j i*(x*s))) := by simpa only [hh] using hp j i hij.symm D⁻¹.val
  let g := b'⁻¹*a*b*a'⁻¹
  have hg : (σ g).val = pairDiagonal i j E := by
    unfold g
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, Units.val_mul, Units.val_mul, Units.val_mul,
      root_inv hij.symm hb', root_inv hij ha', ha, hb, pairDiagonal_four_transvections hij E x x hE]
  have fg := M.torus_zero hf hn hc hg
  have fbg : Congr (f (b'*g)) (single j i (c j i*(x*s))) := by
    have he := (hf b' g).trans (fb'.add (fg.ad_apply (σ b')))
    simpa only [ad_zero, add_zero] using he
  have lhs := product_formula hf fa fb (ad_fix_single hb hij hij _)
  have rhs := product_formula hf fbg fa' (ad_fix_single ha' hij.symm hij.symm _)
  rw [show b'*g*a' = a*b by unfold g; group] at rhs
  obtain ⟨q, hq⟩ := compare_products (lhs.symm.trans rhs)
  exact opposite_entries hij hx hs (by rw [map_mul, Units.val_mul, ha, hb]) hq

theorem potentials [Nonempty n] (hf : Crossed σ f) (hn : Normalized σ f)
    (hc : M.Slopes f c) (hd : r d ≠ 0) (hp : M.Pure f c d)
    (hu : ∀ z : R, IsUnit (1+t*z)) : ∃ B : n → F, ∀ i j, i ≠ j → c i j = B j - B i := by
  obtain ⟨k⟩ := ‹Nonempty n›
  refine ⟨fun j => if k = j then 0 else c k j, fun i j hij => ?_⟩
  by_cases hki : k = i
  · subst i; simp [hij]
  by_cases hkj : k = j
  · subst j
    simp [hki]
    exact eq_neg_of_add_eq_zero_left (M.opposite hf hn hc hd hp hu hij)
  simp only [if_neg hki, if_neg hkj]
  linear_combination -(M.chain hf hd hp hki hij hkj)

/-- A coboundary removes the entire cocycle on a common principal
sublattice in every root subgroup. -/
theorem kill_roots [Nonempty n] (hf : Crossed σ f) (hn : Normalized σ f)
    (hc : M.Slopes f c) (hu : ∀ z : R, IsUnit (1+t*z)) :
    ∃ d, r d ≠ 0 ∧ ∃ B : Matrix n n F,
      ∀ i j, i ≠ j → ∀ x, Congr (adjust σ f B (M.u i j (d*x))) 0 := by
  obtain ⟨d, hd, hp⟩ := M.pure_deep hf hn hc
  obtain ⟨B, hB⟩ := M.potentials hf hn hc hd hp hu
  refine ⟨d, hd, diagonal B, fun i j hij x => ?_⟩
  have hdiag : OnDiag (diagonal B) := fun a b hab => diagonal_apply_ne B hab
  rw [adjust, boundary, ad_root_diag hij (M.mat i j hij (d*x)) hdiag,
    diagonal_apply_eq, diagonal_apply_eq, ← hB i j hij, mul_comm _ (c i j)]
  simpa only [sub_self] using (hp i j hij x).sub
    (Congr.refl (single i j (c i j * r (t*(d*x)))))

end RootLattice
end NewProof.Diagonal
