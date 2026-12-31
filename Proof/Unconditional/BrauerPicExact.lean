module

public import Unconditional.BrauerNormScalar
public import Unconditional.GlobalNormSupport
public import Unconditional.GlobalNormKernel

@[expose] public section


/-! Exactness of the cyclic complex on the degree-zero class group.
The norm-support theorem and descent give the invariants; finite
cardinality then gives the kernel of the norm. -/
noncomputable section
namespace GlobalProof.FF.Brauer.ConstantExtension
open GroundTheory.FunctionField
set_option Elab.async false
set_option maxRecDepth 8600
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 125000

variable {k K E : Type} [Field k] [Finite k] [Field K] [Algebra k K] [IsFunctionField k K]
  [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E] [IsFunctionField k E]
  [FiniteDimensional K E] [IsGalois K E] [Infinite K]
  {m : ℕ} [NeZero m] (M : ConstantExtension k K m E)
  (k₀ : Type) [Field k₀] [Finite k₀] [Algebra (RatFunc k₀) K] [FunctionField k₀ K]
  (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
include M k₀ full

theorem invariant_norm (x : Pic k E) (hx : movePic M.frob x = x) (hz : Pic.deg x = 0) :
    ∃ y : Pic k E, normPic K y = x := by
  obtain ⟨B,hB,hi⟩ := M.invariant_representative full x hx
  obtain ⟨A,rfl⟩ := pull_exists B hi
  have hA : cl A ∈ Pic0 k K := (M.pullPic_zero _).mp (by rw [M.pullPic_apply,hB,hz])
  let H : AddSubgroup (Pic k K) := (normPic K).range.comap M.pullPic
  have h : Pic0 k K ≤ H := by
    apply Kummer.pic_norm_support_any k K m
    intro v
    obtain ⟨P,hP⟩ := M.prime_preimage k₀ full v
    change M.pullPic ((m / Nat.gcd m v.deg) • cl (Finsupp.single v 1)) ∈ (normPic K).range
    refine ⟨cl P,?_⟩
    rw [normPic_apply,hP,← map_nsmul,Finsupp.smul_single,nsmul_eq_mul,mul_one,M.pullPic_apply]
  obtain ⟨y,hy⟩ : ∃ y, normPic K y = M.pullPic (cl A) := h hA
  exact ⟨y,hy.trans hB⟩

theorem pic_exact (x : Pic k E) (hx : normPic K x = 0) :
    ∃ y : Pic k E, movePic M.frob y - y = x := by
  let : Finite (Pic0 k E) := EulerGrowth.pic_finite k E
  let N : Pic0 k E →+ Pic0 k E :=
    ((normPic K).comp (Pic0 k E).subtype).codRestrict (Pic0 k E)
      (fun a => (normPic_zero _).mpr a.property)
  let T : Pic0 k E →+ Pic0 k E :=
    ((movePic M.frob).comp (Pic0 k E).subtype).codRestrict (Pic0 k E)
      (fun a => (movePic_zero _ _).mpr a.property)
  let d := T - AddMonoidHom.id (Pic0 k E)
  have a (u : Pic0 k E) : N (d u) = 0 := by
    apply Subtype.ext
    change normPic K (movePic M.frob u.val - u.val) = 0
    obtain ⟨D,hD⟩ := cl_surjective u.val
    rw [← hD,map_sub,movePic_apply,normPic_apply,normPic_apply,normDiv_move,sub_self]
  have b (u : Pic0 k E) (hu : d u = 0) : ∃ v : Pic0 k E, N v = u := by
    have he : movePic M.frob u.val - u.val = 0 := congrArg Subtype.val hu
    obtain ⟨v,hv⟩ := M.invariant_norm k₀ full u.val (sub_eq_zero.mp he) u.property
    exact ⟨⟨v,(normPic_zero (K:=K) v).mp (by rw [hv]; exact u.property)⟩,Subtype.ext hv⟩
  let y : Pic0 k E := ⟨x,(normPic_zero (K:=K) x).mp (by rw [hx,map_zero])⟩
  obtain ⟨z,hz⟩ := Kummer.norm_ker N d a b y (Subtype.ext hx)
  exact ⟨z.val,congrArg Subtype.val hz⟩

#print axioms invariant_norm
#print axioms pic_exact
end GlobalProof.FF.Brauer.ConstantExtension
end
