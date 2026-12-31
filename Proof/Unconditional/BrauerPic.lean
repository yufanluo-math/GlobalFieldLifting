module

public import Unconditional.BrauerNormDiv
public import Unconditional.EulerPic

@[expose] public section


/-! Degree-zero classes and functoriality. Over finite constants the
degree-zero subgroup is finite. Thus a homomorphism on class groups
taking some prime to a nonzero effective class preserves and reflects
degree zero. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.FunctionField
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 115000

private theorem ker_finite_iff {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (a : A →+ ℤ) (b : B →+ ℤ) [Finite a.ker] (f : A →+ B) (u : A)
    (ha : a u ≠ 0) (hb : b (f u) ≠ 0) (x : A) : b (f x) = 0 ↔ a x = 0 := by
  let y : a.ker := ⟨a u • x - a x • u,by
    rw [AddMonoidHom.mem_ker,map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,
      Int.cast_id,Int.cast_id,mul_comm,sub_self]⟩
  let φ := b.comp (f.comp a.ker.subtype)
  have h : addOrderOf y • φ y = 0 := by rw [← map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
  have hy : b (f (a u • x - a x • u)) = 0 :=
    (smul_eq_zero.mp h).resolve_left (addOrderOf_pos y).ne'
  rw [map_sub,map_sub,map_zsmul,map_zsmul,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,
    Int.cast_id,Int.cast_id,sub_eq_zero] at hy
  constructor
  · intro ht
    rw [ht,mul_zero] at hy
    exact (mul_eq_zero.mp hy.symm).resolve_right hb
  · intro ht
    rw [ht,zero_mul] at hy
    exact (mul_eq_zero.mp hy).resolve_left ha

variable {k K E : Type} [Field k] [Finite k] [Field K] [Algebra k K]
  [Field E] [Algebra k E] [IsFunctionField k E]

abbrev cl : Divisor k E →+ Pic k E := QuotientAddGroup.mk' (principalDivisors k E)

omit [Finite k] in
theorem cl_surjective : Function.Surjective (cl (k:=k) (E:=E)) :=
  QuotientAddGroup.mk'_surjective _

omit [Finite k] in
theorem cl_zero (D : Divisor k E) : cl D = 0 ↔ ∃ x : E, x ≠ 0 ∧ divisor x = D :=
  (QuotientAddGroup.eq_zero_iff _).trans mem_principalDivisors

omit [Finite k] in
theorem cl_divisor {x : E} (hx : x ≠ 0) : cl (divisor x : Divisor k E) = 0 :=
  (cl_zero _).mpr ⟨x,hx,rfl⟩

omit [Finite k] in
theorem cl_degree (D : Divisor k E) : Pic.deg (cl D) = Divisor.deg D := rfl

section
variable [IsFunctionField k K]

def onClasses (f : Divisor k K →+ Divisor k E)
    (hf : ∀ x : K, x ≠ 0 → cl (f (divisor x)) = 0) : Pic k K →+ Pic k E :=
  QuotientAddGroup.lift (principalDivisors k K) (cl.comp f) (by
    intro D h
    obtain ⟨x,hx,rfl⟩ := mem_principalDivisors.mp h
    exact hf x hx)

omit [Finite k] in
theorem onClasses_apply (f : Divisor k K →+ Divisor k E)
    (hf : ∀ x : K, x ≠ 0 → cl (f (divisor x)) = 0) (D : Divisor k K) :
    onClasses f hf (cl D) = cl (f D) := rfl

theorem class_degree_zero (f : Pic k K →+ Pic k E)
    (hf : ∀ D : Divisor k K, 0 ≤ D → D ≠ 0 →
      ∃ A : Divisor k E, 0 ≤ A ∧ A ≠ 0 ∧ f (cl D) = cl A) (x : Pic k K) :
    Pic.deg (f x) = 0 ↔ Pic.deg x = 0 := by
  obtain ⟨v⟩ := Place.nonempty (k:=k) (K:=K)
  let D : Divisor k K := Finsupp.single v 1
  have hd : 0 ≤ D := Finsupp.single_nonneg.mpr (by decide)
  have hn : D ≠ 0 := by simp [D]
  obtain ⟨A,hA,hA',he⟩ := hf D hd hn
  have hu : Pic.deg (cl D) ≠ 0 := fun h => hn (Divisor.eq_zero_of_deg_eq_zero hd h)
  have hv : Pic.deg (f (cl D)) ≠ 0 := by
    rw [he,cl_degree]
    exact fun h => hA' (Divisor.eq_zero_of_deg_eq_zero hA h)
  let : Finite (Pic0 k K) := EulerGrowth.pic_finite k K
  exact ker_finite_iff Pic.deg Pic.deg f (cl D) hu hv x
end

variable [Algebra K E] [IsScalarTower k K E]
local notation "G" => Gal(E/K)

def movePic (g : G) : Pic k E →+ Pic k E :=
  onClasses (move g) (fun x hx => by rw [move_divisor,cl_divisor ((map_ne_zero g).mpr hx)])

omit [Finite k] in
theorem movePic_apply (g : G) (D : Divisor k E) : movePic g (cl D) = cl (move g D) := rfl

theorem movePic_zero (g : G) (x : Pic k E) : Pic.deg (movePic g x) = 0 ↔ Pic.deg x = 0 :=
  class_degree_zero _ (fun _ h hn => ⟨_,move_nonneg g h,move_ne_zero g hn,rfl⟩) x

variable [FiniteDimensional K E]

def normPic (K : Type) [Field K] [Algebra k K] [Algebra K E]
    [IsScalarTower k K E] [FiniteDimensional K E] : Pic k E →+ Pic k E :=
  onClasses (normDiv K) (fun x hx => by
    rw [normDiv_divisor x hx,cl_divisor (Finset.prod_ne_zero_iff.mpr
      (fun t _ => (map_ne_zero t).mpr hx))])

omit [Finite k] in
theorem normPic_apply (D : Divisor k E) : normPic K (cl D) = cl (normDiv K D) := rfl

theorem normPic_zero (x : Pic k E) : Pic.deg (normPic K x) = 0 ↔ Pic.deg x = 0 :=
  class_degree_zero _ (fun _ h hn => ⟨_,normDiv_nonneg h,normDiv_positive h hn,rfl⟩) x

namespace ConstantExtension
variable [IsGalois K E] [Infinite K] [IsFunctionField k K] {m : ℕ} [NeZero m]
    (M : ConstantExtension k K m E)

def pullPic : Pic k K →+ Pic k E :=
  onClasses (pull E) (fun x hx => by
    rw [M.pull_divisor,cl_divisor ((map_ne_zero (algebraMap K E)).mpr hx)])

theorem pullPic_apply (D : Divisor k K) : M.pullPic (cl D) = cl (pull E D) := rfl

theorem pullPic_zero (x : Pic k K) : Pic.deg (M.pullPic x) = 0 ↔ Pic.deg x = 0 :=
  class_degree_zero _ (fun _ h hn => ⟨_,pull_nonneg h,fun he =>
    hn (pull_injective (he.trans (map_zero _).symm)),rfl⟩) x

end ConstantExtension
#print axioms movePic_zero
#print axioms normPic_zero
#print axioms ConstantExtension.pullPic_zero
end GlobalProof.FF.Brauer
end
