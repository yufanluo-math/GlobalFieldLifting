module

public import Unconditional.EulerJordanAction
public import Unconditional.EulerGrowth

@[expose] public section


/-!
# Filtration of the twisted modules

The bottom coefficient embeds at index zero. Deleting that coefficient
gives the next shorter block and preserves the action.
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof.Selmer
set_option maxRecDepth 11500
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 155000
set_option Elab.async false

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    (T : Action R G) {N : ℕ} [NeZero N] (q : G →* Multiplicative (ZMod N))
    (hq : IsLocallyConstant q) {n : ℕ}

def head (n : ℕ) : T.M →ₗ[R] (Fin (n+1) → T.M) where
  toFun x i := if i.val = 0 then x else 0
  map_add' _ _ := by funext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' _ _ := by funext i; simp only [Pi.smul_apply,RingHom.id_apply]; split <;> simp

def tail (n : ℕ) : (Fin (n+1) → T.M) →ₗ[R] (Fin n → T.M) where
  toFun x i := x i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem head_apply (x : T.M) (i : Fin (n+1)) :
    head T n x i = if i.val = 0 then x else 0 := rfl

theorem tail_apply (x : Fin (n+1) → T.M) (i : Fin n) :
    tail T n x i = x i.succ := rfl

theorem block_head (x : T.M) (n k : ℕ) :
    (block R T.M (n+1)^k) (head T n x) = head T n x := by
  induction k with
  | zero => rw [pow_zero,Module.End.one_apply]
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,block,LinearMap.add_apply,Module.End.one_apply]
    rw [add_eq_right]
    funext i
    rw [shift_apply]
    split
    · rw [head_apply]
      simp
    · rfl

theorem tail_shift (x : Fin (n+1) → T.M) :
    tail T n (shift R T.M (n+1) x) = shift R T.M n (tail T n x) := by
  funext i
  rw [tail_apply,shift_apply,shift_apply]
  simp only [Fin.val_succ,Nat.add_lt_add_iff_right]
  split
  · rfl
  · rfl

theorem tail_block (x : Fin (n+1) → T.M) (k : ℕ) :
    tail T n ((block R T.M (n+1)^k) x) = (block R T.M n^k) (tail T n x) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,Module.End.one_apply,Module.End.one_apply]
  | succ k ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,block,block,
      LinearMap.add_apply,LinearMap.add_apply,Module.End.one_apply,Module.End.one_apply,
      map_add,tail_shift]
    exact congrArg (fun y => shift R T.M n y + y) ih

variable (h : block R T.M (n+1) ^ N = 1) (h' : block R T.M n ^ N = 1)

def incl : T.Hom (layer T q hq h) where
  map := head T n
  equiv g x := by
    funext i
    change head T n (T.act g x) i =
      T.act g (((block R T.M (n+1)) ^ (q g).toAdd.val) (head T n x) i)
    rw [block_head,head_apply,head_apply]
    split
    · rfl
    · exact (map_zero _).symm

def proj : (layer T q hq h).Hom (layer T q hq h') where
  map := tail T n
  equiv g x := by
    funext i
    change T.act g (((block R T.M (n+1)) ^ (q g).toAdd.val) x i.succ) =
      T.act g (((block R T.M n) ^ (q g).toAdd.val) (tail T n x) i)
    exact congrArg (T.act g) (congrFun (tail_block T (n:=n) x (q g).toAdd.val) i)

theorem layer_exact : Action.Exact (incl T q hq h) (proj T q hq h h') := by
  constructor
  · intro x y he
    exact congrFun he 0
  · intro x
    refine ⟨Fin.cons (α:=fun _ : Fin (n+1) => T.M) 0 x,?_⟩
    exact funext fun i => Fin.cons_succ (α:=fun _ : Fin (n+1) => T.M) 0 x i
  · intro x
    constructor
    · intro he
      refine ⟨x 0,?_⟩
      change head T n (x 0) = x
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        rw [head_apply,if_neg (by simp)]
        exact (congrFun he i).symm
    · rintro ⟨y,rfl⟩
      funext i
      change head T n y i.succ = 0
      rw [head_apply,if_neg (by simp)]

#print axioms layer_exact
end GlobalProof.FF.EulerGrowth
end
