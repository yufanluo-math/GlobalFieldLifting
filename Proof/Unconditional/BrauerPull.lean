module

public import Unconditional.BrauerConstantTrace
public import Unconditional.CGDivisorDegree

@[expose] public section


/-! Pullback of divisors and descent of invariant divisors. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open GroundTheory.FunctionField
open scoped Classical
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 118000

variable {k K E : Type} [Field k] [Field K] [Algebra k K]
  [Field E] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
local notation "G" => Gal(E/K)

def move (g : G) : Divisor k E →+ Divisor k E where
  toFun D := Finsupp.ofSupportFinite (fun w => D (turn g w)) (by
    apply (D.support.finite_toSet.image (turn g⁻¹)).subset
    intro w hw
    refine ⟨turn g w,Finsupp.mem_support_iff.mpr hw,?_⟩
    rw [← turn_mul,mul_inv_cancel,turn_identity])
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

theorem move_apply (g : G) (D : Divisor k E) (w : Place k E) : move g D w = D (turn g w) := rfl

theorem move_mul (g h : G) (D : Divisor k E) : move (g*h) D = move g (move h D) := by
  ext w
  simp only [move_apply,turn_mul]

theorem move_id (D : Divisor k E) : move (1 : G) D = D := by
  ext w
  rw [move_apply,turn_identity]

theorem move_nonneg (g : G) {D : Divisor k E} (h : 0 ≤ D) : 0 ≤ move g D :=
  Finsupp.le_def.mpr fun _ => Finsupp.le_def.mp h _

theorem move_ne_zero (g : G) {D : Divisor k E} (h : D ≠ 0) : move g D ≠ 0 := by
  intro hz
  apply h
  rw [← move_id (K:=K) D,← inv_mul_cancel g,move_mul,hz,map_zero]

variable [IsFunctionField k E]

theorem move_divisor (g : G) (x : E) : move g (divisor x : Divisor k E) = divisor (g x) := by
  ext w
  exact ord_turn g w x

variable [Finite k] [Infinite K] [FiniteDimensional K E] [IsGalois K E]

def pull (E : Type) [Field E] [Algebra k E] [IsFunctionField k E]
    [Algebra K E] [IsScalarTower k K E] [FiniteDimensional K E] [IsGalois K E] :
    Divisor k K →+ Divisor k E where
  toFun D := Finsupp.ofSupportFinite (fun w => D (below K w)) (by
    apply (D.support.finite_toSet.biUnion fun v _ => below_finite (E:=E) K v).subset
    intro w hw
    exact Set.mem_iUnion.mpr ⟨below K w,Set.mem_iUnion.mpr ⟨Finsupp.mem_support_iff.mpr hw,rfl⟩⟩)
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

theorem pull_apply (D : Divisor k K) (w : Place k E) :
    pull E D w = D (below K w) := rfl

theorem pull_injective : Function.Injective (pull (k:=k) (K:=K) E) := by
  intro A B h
  ext v
  obtain ⟨w,rfl⟩ := below_surj (E:=E) K v
  exact DFunLike.congr_fun h w

theorem pull_nonneg {D : Divisor k K} (h : 0 ≤ D) : 0 ≤ pull E D :=
  Finsupp.le_def.mpr fun _ => Finsupp.le_def.mp h _

theorem move_pull (g : G) (D : Divisor k K) : move g (pull E D) = pull E D := by
  ext w
  rw [move_apply,pull_apply,pull_apply,below_turn]

theorem pull_exists (A : Divisor k E) (h : ∀ g : G, move g A = A) :
    ∃ B : Divisor k K, pull E B = A := by
  choose t ht using below_surj (k:=k) (E:=E) K
  let B : Divisor k K := Finsupp.ofSupportFinite (fun v => A (t v)) (by
    apply (A.support.finite_toSet.image (below K)).subset
    intro v hv
    exact ⟨t v,Finsupp.mem_support_iff.mpr hv,ht v⟩)
  refine ⟨B,?_⟩
  ext w
  obtain ⟨g,hg⟩ := orbit_of_below K w (t (below K w)) (ht (below K w)).symm
  change A (t (below K w)) = A w
  rw [← hg,← move_apply,h]

variable [IsFunctionField k K] {m : ℕ} [NeZero m]
namespace ConstantExtension
variable (M : ConstantExtension k K m E)
include M

theorem pull_divisor (x : K) : pull E (divisor x : Divisor k K) = divisor (algebraMap K E x) := by
  ext w
  exact (M.ord_base w x).symm

end ConstantExtension

#print axioms pull_exists
#print axioms ConstantExtension.pull_divisor
end GlobalProof.FF.Brauer
end
