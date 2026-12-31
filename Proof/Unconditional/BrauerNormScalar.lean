module

public import Unconditional.BrauerPic
public import Unconditional.BrauerNormPreimage

@[expose] public section


/-! Correcting a norm by a scalar from the constant field. -/
noncomputable section
namespace GlobalProof.FF.Brauer.ConstantExtension
open GroundTheory.FunctionField
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 110000

variable {k K E : Type} [Field k] [Finite k] [Field K] [Algebra k K] [IsFunctionField k K]
  [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E] [IsFunctionField k E]
  [FiniteDimensional K E] [IsGalois K E] {m : ℕ} [NeZero m] (M : ConstantExtension k K m E)
  (full : ∀ x : K, IsAlgebraic k x → x ∈ Set.range (algebraMap k K))
local notation "G" => Gal(E/K)
include M full

theorem adjust (x : E) (hx : x ≠ 0) (hf : ∀ g : G, g x = x)
    (y : E) (hy : y ≠ 0) (hd : normDiv K (divisor y : Divisor k E) = divisor x) :
    ∃ z : E, z ≠ 0 ∧ divisor z = (divisor y : Divisor k E) ∧ (∏ g : G, g z) = x := by
  let t := ∏ g : G, g y
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun g _ => (map_ne_zero g).mpr hy)
  have fix (g : G) : g t = t := by
    unfold t
    rw [map_prod]
    exact Fintype.prod_bijective (fun h : G => g*h) (Group.mulLeft_bijective g) _ _ (fun _ => rfl)
  have hc : IsAlgebraic k (x/t) := by
    rw [← Divisor.mem_L_zero,Divisor.mem_L_iff_le (div_ne_zero hx ht),divisor_div hx ht]
    rw [normDiv_divisor y hy] at hd
    change divisor t = (divisor x : Divisor k E) at hd
    rw [hd,sub_self,add_zero]
  obtain ⟨u,hu,ha,he⟩ := M.constant_norm full _ (div_ne_zero hx ht) hc
    (fun g => by rw [map_div₀,hf,fix])
  refine ⟨u*y,mul_ne_zero hu hy,?_,?_⟩
  · rw [divisor_mul hu hy,divisor_eq_zero_of_isAlgebraic ha hu,zero_add]
  · simp only [map_mul,Finset.prod_mul_distrib,he]
    exact div_mul_cancel₀ _ ht

theorem invariant_representative (x : Pic k E) (hx : movePic M.frob x = x) :
    ∃ B : Divisor k E, cl B = x ∧ ∀ g : G, move g B = B := by
  obtain ⟨A,rfl⟩ := cl_surjective x
  have hd : cl (move M.frob A - A) = 0 := by rw [map_sub,← movePic_apply,hx,sub_self]
  obtain ⟨y,hy,he⟩ := (cl_zero _).mp hd
  have hz : normDiv K (divisor y : Divisor k E) = divisor (1 : E) := by
    rw [he,map_sub,normDiv_move,sub_self,divisor_one]
  obtain ⟨z,_,hdz,hprod⟩ := M.adjust full 1 one_ne_zero (fun g => map_one g) y hy hz
  have hn : Algebra.norm K z = 1 := by
    apply (algebraMap K E).injective
    rw [Algebra.norm_eq_prod_automorphisms,hprod,map_one]
  have gen (g : G) : g ∈ Subgroup.zpowers M.frob := by
    obtain ⟨n,rfl⟩ := M.frob_gen g
    exact Subgroup.npow_mem_zpowers _ _
  let : IsCyclic G := ⟨⟨M.frob,gen⟩⟩
  obtain ⟨w,hw⟩ := groupCohomology.exists_div_of_norm_eq_one gen hn
  let B : Divisor k E := A + divisor w.val
  have hB : move M.frob B = B := by
    rw [← hw,divisor_div w.ne_zero ((map_ne_zero M.frob).mpr w.ne_zero),he] at hdz
    unfold B
    rw [map_add,move_divisor]
    exact sub_eq_sub_iff_add_eq_add.mp hdz.symm |>.trans (add_comm _ _)
  refine ⟨B,by unfold B; rw [map_add,cl_divisor w.ne_zero,add_zero],?_⟩
  intro g
  obtain ⟨n,rfl⟩ := M.frob_gen g
  induction n with
  | zero => rw [pow_zero,move_id]
  | succ n ih => rw [pow_succ,move_mul,hB,ih]

#print axioms invariant_representative
#print axioms adjust
end GlobalProof.FF.Brauer.ConstantExtension
end
