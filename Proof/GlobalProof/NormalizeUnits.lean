module

public import GlobalProof.LocalFrameComparison
public import NewProof.MovingNumberUnits
public import NewProof.MovingNumberDegree

@[expose] public section


/-!
# Valuation and unramified character of the completion

Only fixed elements of the separable closure are assigned their
valuation on the base field. The additive character sends arithmetic
Frobenius to one.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Moving.Number ValuativeRel GroundTheory.LocalField
open GroundTheory.LocalField.Abstract
set_option maxRecDepth 9000
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 90000
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [Algebra F E] [IsSepClosure F E]

def fromFixed (x : Eˣ) : F := Function.invFun (algebraMap F E) x.val
def order (x : Eˣ) : ℤ := ord (fromFixed F x)
variable (x y : Eˣ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F E] in
lemma fromFixed_eq {a : F} (e : x.val = algebraMap F E a) : fromFixed F x = a := by
  rw [fromFixed,e]
  exact Function.leftInverse_invFun (algebraMap F E).injective _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma fromFixed_image (h : ∀ g : Gal(E/F), g • x = x) :
    algebraMap F E (fromFixed F x) = x.val := by
  apply Function.invFun_eq
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed x.val).mpr
  exact fun g => congrArg Units.val (h g)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma fromFixed_ne (h : ∀ g : Gal(E/F), g • x = x) : fromFixed F x ≠ 0 := by
  intro e
  have t := fromFixed_image F x h
  rw [e,map_zero] at t
  exact x.ne_zero t.symm

theorem order_div (hx : ∀ g : Gal(E/F), g • x = x) (hy : ∀ g : Gal(E/F), g • y = y) (i : ℤ) :
    order F (x/y^i) = order F x - i * order F y := by
  have e : fromFixed F (x/y^i) = fromFixed F x/(fromFixed F y)^i :=
    fromFixed_eq F _ (by rw [Units.val_div_eq_div_val,Units.val_zpow_eq_zpow_val,
      map_div₀,map_zpow₀,fromFixed_image F x hx,fromFixed_image F y hy])
  unfold order ord
  rw [e,map_div₀,map_zpow₀,WithZero.log_div ((normalizedValuation F).ne_zero_iff.mpr
    (fromFixed_ne F x hx)) (zpow_ne_zero _ ((normalizedValuation F).ne_zero_iff.mpr
    (fromFixed_ne F y hy))),WithZero.log_zpow,zsmul_eq_mul,mul_neg]
  abel

theorem fixesUnit {m : ℕ} (hm : (m : 𝓀[F]) ≠ 0)
    (hx : ∀ g : Gal(E/F), g • (x^m) = x^m) (hz : order F (x^m) = 0)
    (g : Gal(E/F)) (hg : unramifiedDegree F E g = 1) : g • x = x := by
  have t := normalizedValuation_eq_exp_ord (fromFixed_ne F _ hx)
  rw [show ord _ = 0 from hz,neg_zero,WithZero.exp_zero] at t
  have h : valuation F (fromFixed F (x^m)) = 1 := by
    rw [← map_one (valuation F),← normalizedValuation_eq_iff,map_one,t]
  have e : x.val^m = algebraMap F E (fromFixed F (x^m)) := by
    rw [fromFixed_image F _ hx,Units.val_pow_eq_pow_val]
  exact Units.ext (fix_unit_root h hm e g hg)

variable (E) (m : ℕ) [NeZero m]
def deg (x : Gal(E/F)) : ZMod m :=
  ProfiniteInteger.proj ⟨m,NeZero.pos m⟩ (unramifiedDegree F E x).toAdd

variable {E m}
theorem deg_mul (x y : Gal(E/F)) :
    deg F E m (x*y) = deg F E m x + deg F E m y := by
  unfold deg
  rw [map_mul]
  exact map_add _ _ _

theorem deg_lc : IsLocallyConstant (deg F E m) := by
  have hc : Continuous (unramifiedDegree F E) := continuous_unramifiedDegree
  exact (IsLocallyConstant.of_discrete (id : ZMod m → ZMod m)).comp_continuous
    ((ProfiniteInteger.continuous_proj ⟨m,NeZero.pos m⟩).comp (continuous_toAdd.comp hc))

theorem deg_zero (x : Gal(E/F)) (h : unramifiedDegree F E x = 1) : deg F E m x = 0 := by
  rw [deg,h]
  exact map_zero _

theorem deg_frob (x : Gal(E/F)) (h : unramifiedDegree F E x = Multiplicative.ofAdd 1) :
    deg F E m x = 1 := by
  rw [deg,h]
  exact map_one _

#print axioms fixesUnit
#print axioms deg_lc
end GlobalProof.FF.Normalize
end
