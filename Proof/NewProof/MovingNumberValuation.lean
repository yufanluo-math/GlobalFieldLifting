module

public import NewProof.MovingNumberUnits

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Normalized valuation on elements fixed by the actual local Galois group. -/
noncomputable section
namespace NewProof.Moving.Number
open NumberField IsDedekindDomain NewProof.Local Inertia
set_option maxRecDepth 8000
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 65000

variable {K : Type} [Field K] [NumberField K] {p m : ℕ} [Fact p.Prime]
  {M : Orientation K} {ζ : AlgebraicClosure K}

abbrev Closure (v : FinPlace K) := AlgebraicClosure (v.adicCompletion K)


def localBase (v : FinPlace K) (a : (Closure v)ˣ) : v.adicCompletion K :=
  Function.invFun (algebraMap (v.adicCompletion K) (Closure v)) a.val

def localOrder (v : FinPlace K) (a : (Closure v)ˣ) : ℤ :=
  -WithZero.log (Valued.v (localBase v a))

variable (v : FinPlace K) (a b : (Closure v)ˣ)

theorem localBase_eq {x : v.adicCompletion K}
    (e : a.val = algebraMap _ _ x) : localBase v a = x := by
  rw [localBase,e]
  exact Function.leftInverse_invFun (algebraMap (v.adicCompletion K) (Closure v)).injective _

theorem localBase_fixed (h : ∀ g : FinGroup v, g • a = a) :
    algebraMap _ _ (localBase v a) = a.val := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  apply Function.invFun_eq
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed a.val).mpr
  exact fun g => congrArg Units.val (h g)

theorem localBase_ne (h : ∀ g : FinGroup v, g • a = a) : localBase v a ≠ 0 := by
  intro e
  have t := localBase_fixed v a h
  rw [e,map_zero] at t
  exact a.ne_zero t.symm

theorem localOrder_div (ha : ∀ g : FinGroup v, g • a = a)
    (hb : ∀ g : FinGroup v, g • b = b) (j : ℤ) :
    localOrder v (a/b^j) = localOrder v a - j * localOrder v b := by
  have e : localBase v (a/b^j) = localBase v a/(localBase v b)^j :=
    localBase_eq v _ (by rw [Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val,
      map_div₀,map_zpow₀,localBase_fixed v a ha,localBase_fixed v b hb])
  unfold localOrder
  rw [e,map_div₀,map_zpow₀,WithZero.log_div (Valued.v.ne_zero_iff.mpr (localBase_ne v a ha))
    (zpow_ne_zero _ (Valued.v.ne_zero_iff.mpr (localBase_ne v b hb))),
    WithZero.log_zpow,zsmul_eq_mul,mul_neg]
  abel

theorem fixed_by_inertia (hv : ¬ Above p v) (hm : ∃ k, m = p^k)
    (hb : ∀ g : FinGroup v, g • (b^m) = b^m) (h : localOrder v (b^m) = 0)
    (g : FinGroup v) (hg : g ∈ finInertia v) : g • b = b := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  apply Units.ext
  have e : b.val^m = algebraMap _ _ (localBase v (b^m)) := by
    rw [localBase_fixed v _ hb,Units.val_pow_eq_pow_val]
  exact fix_unit_root (value_unit _ (localBase_ne v _ hb) h) (prime_to_residue v hv hm) e g hg

variable [NeZero m]

omit [Fact p.Prime] in
theorem tame_root (hv : ¬ Above p v) (j : FinEmbedding (AlgebraicClosure K) v)
    (hz : IsPrimitiveRoot ζ m) (norm : M.NormalizedAt p m ζ) :
    ∃ r : (Closure v)ˣ, (∀ g : FinGroup v, g • r^m = r^m) ∧ localOrder v (r^m) = 1 ∧
      (M.τ v j • r)/r = (roots (hz.map_of_injective j.injective) 1).toMul := by
  obtain ⟨x,y,hx,ord,e,t⟩ := norm v hv j
  have hy : y ≠ 0 := by
    intro h
    rw [h,zero_pow (NeZero.ne _)] at e
    exact ((map_ne_zero_iff _ (algebraMap (v.adicCompletion K) (Closure v)).injective).mpr hx) e.symm
  let r := Units.mk0 y hy
  have er : (r^m).val = algebraMap _ _ x := by rw [Units.val_pow_eq_pow_val]; exact e
  refine ⟨r,?_,?_,?_⟩
  · intro g
    apply Units.ext
    change g (r^m).val = (r^m).val
    rw [er,g.commutes]
  · rw [localOrder,localBase_eq v _ er]
    exact ord
  · apply Units.ext
    rw [Units.val_div_eq_div_val,roots_one,div_eq_iff r.ne_zero]
    exact t

#print axioms fixed_by_inertia
#print axioms tame_root
end NewProof.Moving.Number
