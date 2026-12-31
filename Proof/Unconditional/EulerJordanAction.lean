module

public import Unconditional.EulerJordan
public import Unconditional.GlobalShift

@[expose] public section


/-!
# Diagonal action twisted by a single Jordan block
-/
noncomputable section
namespace GlobalProof.FF.EulerGrowth
open NewProof.Selmer GlobalProof.FF.GlobalLong
set_option maxRecDepth 11500
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 155000
set_option Elab.async false

theorem pow_mod {M : Type} [Monoid M] {x : M} {N : ℕ} (h : x^N = 1) (m : ℕ) :
    x ^ (m % N) = x ^ m := by
  calc
    _ = x ^ (m % N) * (x ^ N) ^ (m / N) := by rw [h,one_pow,mul_one]
    _ = x ^ m := by rw [← pow_mul,← pow_add,Nat.mod_add_div]

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
    (T : Action R G) {N : ℕ} [NeZero N] (q : G →* Multiplicative (ZMod N))
    (hq : IsLocallyConstant q) {n : ℕ}

def diagonal (T : Action R G) (n : ℕ) : G →* Module.End R (Fin n → T.M) where
  toFun g := (T.act g).toLinearMap.compLeft (Fin n)
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    change T.act 1 (x i) = x i
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext i
    change T.act (g*h) (x i) = T.act g (T.act h (x i))
    rw [map_mul,LinearEquiv.mul_apply]

theorem diag_apply (g : G) (x : Fin n → T.M) (i : Fin n) :
    diagonal T n g x i = T.act g (x i) := rfl

theorem commute_diag (n : ℕ) (g : G) :
    Commute (diagonal T n g) (block R T.M n) := by
  apply Commute.add_right _ (Commute.one_right _)
  apply LinearMap.ext
  intro x
  funext i
  rw [Module.End.mul_apply,Module.End.mul_apply,diag_apply,shift_apply,shift_apply]
  split
  · rfl
  · exact map_zero _

variable (period : block R T.M n ^ N = 1)

def twist : G →* Module.End R (Fin n → T.M) where
  toFun g := diagonal T n g * block R T.M n ^ (q g).toAdd.val
  map_one' := by
    rw [map_one,map_one]
    change 1 * block R T.M n ^ (0 : ZMod N).val = _
    rw [ZMod.val_zero,pow_zero,one_mul]
  map_mul' g h := by
    rw [map_mul,map_mul,toAdd_mul,ZMod.val_add,pow_mod period,pow_add]
    rw [mul_assoc,← mul_assoc (diagonal T n h),
      ((commute_diag T n h).pow_right _).eq,mul_assoc,mul_assoc]

def toAut {V : Type} [AddCommGroup V] [Module R V]
    (f : G →* Module.End R V) : G →* (V ≃ₗ[R] V) where
  toFun g := LinearEquiv.ofLinearMap (f g) (f g⁻¹)
    (show f g * f g⁻¹ = (1 : Module.End R V) by rw [← map_mul,mul_inv_cancel,map_one])
    (show f g⁻¹ * f g = (1 : Module.End R V) by rw [← map_mul,inv_mul_cancel,map_one])
  map_one' := LinearEquiv.ext (fun x => show f 1 x = x by rw [map_one]; rfl)
  map_mul' g h := LinearEquiv.ext (fun x => show f (g*h) x = f g (f h x) by
    rw [map_mul,Module.End.mul_apply])

def layer : Action R G where
  M := ModuleCat.of R (Fin n → T.M)
  act := toAut (twist T q period)
  lc x := by
    apply finite_pi
    intro i
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    let y := ((block R T.M n)^(q g).toAdd.val) x
    filter_upwards [hq.eventually_eq g,(T.lc (y i)).eventually_eq g] with h he hv
    change T.act h (((block R T.M n)^(q h).toAdd.val) x i) = _
    rw [he]
    exact hv

theorem layer_apply (g : G) (x : Fin n → T.M) (i : Fin n) :
    (layer T q hq period).act g x i =
      T.act g (((block R T.M n) ^ (q g).toAdd.val) x i) := rfl

theorem layer_ker {g : G} (hg : g ∈ q.ker) (x : Fin n → T.M) (i : Fin n) :
    (layer T q hq period).act g x i = T.act g (x i) := by
  rw [layer_apply,MonoidHom.mem_ker.mp hg]
  change T.act g ((block R T.M n ^ (0 : ZMod N).val) x i) = _
  rw [ZMod.val_zero,pow_zero,Module.End.one_apply]

theorem layer_generator {g : G} (hg : (q g).toAdd = 1) (x : Fin n → T.M) (i : Fin n) :
    (layer T q hq period).act g x i = T.act g (shift R T.M n x i + x i) := by
  rw [layer_apply,hg,ZMod.val_one_eq_one_mod,pow_mod period,pow_one]
  rfl

#print axioms layer
#print axioms layer_generator
end GlobalProof.FF.EulerGrowth
end
