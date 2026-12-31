module

public import NewProof.MovingNumberRoots
public import NewProof.MovingNumberHilbert

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The Kummer coboundary calculation

If a continuous one-cochain in the multiplicative algebraic closure
has root-valued differential, its m-th power is a crossed homomorphism.
Hilbert 90 therefore adjusts the cochain by a coboundary to make it
root-valued, with exactly the same differential.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NewProof.Moving.Number
set_option maxRecDepth 7500
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 75000
variable {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  {m : ℕ} [NeZero m] {ζ : E} (hz : IsPrimitiveRoot ζ m)


theorem cancel_factor {U : Type} [CommGroup U] (a b c d e f : U) :
    a / (d / e) / (b / (d / f)) * (c / (e / f)) = a / b * c := by
  apply Additive.ofMul.injective
  change Additive.ofMul a - (Additive.ofMul d - Additive.ofMul e) -
    (Additive.ofMul b - (Additive.ofMul d - Additive.ofMul f)) +
    (Additive.ofMul c - (Additive.ofMul e - Additive.ofMul f)) =
    Additive.ofMul a - Additive.ofMul b + Additive.ofMul c
  abel

theorem unit_power [IsAlgClosed E] (m : ℕ) [NeZero m] (b : Eˣ) :
    ∃ d : Eˣ, d^m = b := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq b.val (NeZero.pos m)
  have nz : a ≠ 0 := by
    intro e
    exact b.ne_zero (ha.symm.trans (by rw [e,zero_pow (NeZero.ne m)]))
  exact ⟨Units.mk0 a nz,Units.ext ((Units.val_pow_eq_pow_val _ _).trans ha)⟩

omit [IsGalois F E] [NeZero m] in
theorem powered (f : Gal(E/F) → Eˣ)
    (hf : ∀ g h, ((g • f h) / f (g*h) * f g)^m = 1) (g h : Gal(E/F)) :
    (f (g*h))^m = (f g)^m * (g • (f h)^m) := by
  have a := hf g h
  rw [mul_pow,div_pow,div_mul_eq_mul_div,div_eq_one] at a
  rw [← a,mul_comm,smul_pow']

theorem adjust_factor [IsAlgClosed E] (f : Gal(E/F) → Eˣ) (lc : IsLocallyConstant f)
    (hf : ∀ g h, ((g • f h) / f (g*h) * f g)^m = 1) :
    ∃ b : Gal(E/F) → Eˣ, IsLocallyConstant b ∧ (∀ g, b g ^ m = 1) ∧
      ∀ g h, (g • f h) / f (g*h) * f g = (g • b h) / b (g*h) * b g := by
  obtain ⟨d,hd⟩ := hilbert90 (fun g => f g ^ m) (lc.comp (fun a => a^m)) (powered f hf)
  obtain ⟨a,rfl⟩ := unit_power m d
  let b := fun g => f g / (g • a / a)
  have cl : IsLocallyConstant b := lc.div ((lc_orbit a).div (IsLocallyConstant.const a))
  refine ⟨b,cl,?_,?_⟩
  · intro g
    change (f g / (g • a / a))^m = 1
    rw [div_pow,div_pow,hd,smul_pow',div_self']
  · intro g h
    unfold b
    rw [smul_div',smul_div',mul_smul]
    exact (cancel_factor _ _ _ _ _ _).symm

#print axioms adjust_factor
end NewProof.Selmer.Unified
