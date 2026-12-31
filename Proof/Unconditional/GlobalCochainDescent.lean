module
public import Mathlib

public import NewProof.SelmerRamification

@[expose] public section


/-!
# Descent of a cochain whose differential factors through a quotient

When the group acts trivially, such a cochain, after subtraction of the
value at 1, is additive on the kernel and invariant under conjugation
there. If it vanishes on the relevant inertia subgroups, it descends.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof.Selmer
set_option maxHeartbeats 360000
set_option maxRecDepth 8000
set_option Elab.async false

variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {U : V → Type} [∀ v, Group (U v)] [∀ v, TopologicalSpace (U v)]
    {B : Type} [AddCommGroup B] {Y : Places G U} {S : Finset V}

/-- The differential is a function on the quotient. -/
def Primitive (Y : Places G U) (S : Finset V) (f : G → B) : Prop :=
  ∃ z : Y.group S → Y.group S → B, ∀ g h,
    f h - f (g*h) + f g = z (Y.proj S g) (Y.proj S h)

namespace Primitive
variable {f t : G → B} (hf : Primitive Y S f)

include hf in
theorem sub (ht : Primitive Y S t) : Primitive Y S (fun g => f g - t g) := by
  obtain ⟨z,hz⟩ := hf
  obtain ⟨w,hw⟩ := ht
  refine ⟨fun g h => z g h - w g h,fun g h => ?_⟩
  dsimp only
  rw [← hz,← hw]
  abel

include hf in
theorem add_hom (ht : ∀ g h, t (g*h) = t g + t h) :
    Primitive Y S (fun g => f g + t g) := by
  obtain ⟨z,hz⟩ := hf
  refine ⟨z,fun g h => ?_⟩
  dsimp only
  rw [ht,← hz]
  abel

include hf in
theorem mixed (g n : G) (hn : Y.proj S n = 1) :
    f (g*n) = f g + (f n - f 1) ∧ f (n*g) = f (g*n) := by
  obtain ⟨z,hz⟩ := hf
  have a := hz g n
  have b := hz g 1
  have d := hz n g
  have e := hz 1 g
  rw [hn] at a d
  rw [map_one,mul_one] at b
  rw [map_one,one_mul] at e
  have r : f (g*n) = f g + (f n - f 1) := by
    rw [← sub_eq_zero,show f (g*n) - (f g + (f n - f 1)) =
      (f 1 - f g + f g) - (f n - f (g*n) + f g) from by abel,b,a,sub_self]
  refine ⟨r,?_⟩
  rw [r,← sub_eq_zero,show f (n*g) - (f g + (f n - f 1)) =
    (f g - f g + f 1) - (f g - f (n*g) + f n) from by abel,e,d,sub_self]

include hf in
theorem descend (lc : IsLocallyConstant f)
    (kill : ∀ v ∉ S, ∀ g ∈ Y.inertia v, f (Y.loc v g) = f 1) :
    ∃ F : Y.group S → B, IsLocallyConstant F ∧ ∀ g, F (Y.proj S g) = f g := by
  let H : Subgroup G := {
    carrier := {n | Y.proj S n = 1 ∧ f n = f 1}
    one_mem' := ⟨map_one _,rfl⟩
    mul_mem' := by
      rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
      exact ⟨by rw [map_mul,ha,hb,mul_one],
        by rw [(hf.mixed a b hb).1,ea,eb,sub_self,add_zero]⟩
    inv_mem' := by
      rintro a ⟨ha,ea⟩
      have e := (hf.mixed a⁻¹ a ha).1
      rw [inv_mul_cancel,ea,sub_self,add_zero] at e
      exact ⟨by rw [map_inv,ha,inv_one],e.symm⟩ }
  haveI : H.Normal := by
    constructor
    rintro n ⟨hn,en⟩ g
    have eq : Y.proj S (g*n*g⁻¹) = 1 := by rw [map_mul,map_mul,map_inv,hn,mul_one,mul_inv_cancel]
    have a : f (g*n*g⁻¹*g) = f g := by
      rw [inv_mul_cancel_right,(hf.mixed g n hn).1,en,sub_self,add_zero]
    rw [(hf.mixed g _ eq).2,(hf.mixed g _ eq).1] at a
    exact ⟨eq,sub_eq_zero.mp (add_left_cancel (a.trans (add_zero _).symm))⟩
  have closed : IsClosed (H : Set G) := by
    have h : IsClosed ((Y.proj S).ker : Set G) := by rw [Y.proj_ker]; infer_instance
    exact h.inter (lc.isClosed_fiber (f 1))
  have small := Y.minimal S closed (fun v hv g hg => ⟨Y.kill S v hv g hg,kill v hv g hg⟩)
  have factor (x y : G) (h : Y.proj S x = Y.proj S y) : f x = f y := by
    have eq : Y.proj S (x⁻¹*y) = 1 := by rw [map_mul,map_inv,h,inv_mul_cancel]
    have he : f (x⁻¹*y) = f 1 := (small (show x⁻¹*y ∈ Y.kernel S from by
      rw [← Y.proj_ker]; exact eq)).2
    have q := (hf.mixed x _ eq).1
    rw [mul_inv_cancel_left,he,sub_self,add_zero] at q
    exact q.symm
  let s := (Y.quotient S).surjective
  let F (x : Y.group S) := f (Function.surjInv s x)
  have he (g : G) : F (Y.proj S g) = f g := factor _ _ (Function.surjInv_eq s _)
  refine ⟨F,?_,he⟩
  intro W
  apply (Y.quotient S).isCoinducing.isOpen_preimage.mp
  rw [← Set.preimage_comp,show F ∘ Y.proj S = f from funext he]
  exact lc W

end Primitive
#print axioms Primitive.descend
end GlobalProof.FF.Kummer
end
