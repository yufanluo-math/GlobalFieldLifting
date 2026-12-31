module

public import NewProof.MovingNumberHilbert
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Torsion in the multiplicative group with a chosen generator. -/
noncomputable section
namespace NewProof.Moving.Number
set_option maxRecDepth 6500
set_option maxHeartbeats 300000
variable {F E : Type} [Field F] [Field E] [Algebra F E] {m : ℕ} [NeZero m]


def roots {ζ : E} (h : IsPrimitiveRoot ζ m) : ZMod m →+ Additive Eˣ :=
  let z := (h.isUnit (NeZero.ne _)).unit
  ZMod.lift m ⟨zmultiplesHom (Additive Eˣ) (Additive.ofMul z),by
    change (m:ℤ) • (Additive.ofMul z) = 0
    rw [natCast_zsmul]
    apply Additive.toMul.injective
    change z^m = 1
    exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact h.pow_eq_one)⟩

variable {ζ : E} (h : IsPrimitiveRoot ζ m)

theorem roots_cast (a : ℕ) : ((roots h a).toMul).val = ζ^a := by
  rw [← Int.cast_natCast,roots,ZMod.lift_coe]
  change (((a:ℤ) • Additive.ofMul (h.isUnit (NeZero.ne _)).unit).toMul).val = _
  rw [natCast_zsmul]
  exact Units.val_pow_eq_pow_val _ _

theorem roots_val (a : ZMod m) : ((roots h a).toMul).val = ζ^a.val := by
  rw [← roots_cast h,ZMod.natCast_zmod_val]

theorem roots_inj : Function.Injective (roots h) := by
  intro x y e
  apply ZMod.val_injective
  apply h.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← roots_val h,← roots_val h,e]

theorem roots_one : ((roots h 1).toMul).val = ζ := by
  simpa only [Nat.cast_one,pow_one] using roots_cast h 1

theorem act_roots (g : Gal(E/F)) (a : ZMod m) (he : g ζ = ζ^a.val) (y : ZMod m) :
    g • (roots h y).toMul = (roots h (a*y)).toMul := by
  apply Units.ext
  change g ((roots h y).toMul).val = _
  rw [roots_val h,map_pow,he,← pow_mul,← roots_cast h,Nat.cast_mul,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem lc_orbit [IsGalois F E] (b : Eˣ) : IsLocallyConstant (fun g : Gal(E/F) => g • b) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have lc : ∀ᶠ x in nhds g, g⁻¹*x ∈ MulAction.stabilizer Gal(E/F) b.val := by
    have tt : Continuous (fun x : Gal(E/F) => g⁻¹*x) := continuous_const.mul continuous_id
    exact tt.continuousAt.eventually ((stabilizer_isOpen_of_isIntegral b.val).eventually_mem (by
      dsimp only
      rw [inv_mul_cancel]
      exact Subgroup.one_mem _))
  filter_upwards [lc] with x hx
  apply Units.ext
  change g.symm (x b.val) = b.val at hx
  exact g.symm.injective (hx.trans (g.symm_apply_apply _).symm)

#print axioms roots_inj
#print axioms lc_orbit
end NewProof.Moving.Number
