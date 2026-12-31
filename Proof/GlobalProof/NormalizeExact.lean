module

public import GlobalProof.FFScalar
public import NewProof.SelmerUnifiedKummer
public import NewProof.TemporaryCyclicClosed
public import Mathlib.FieldTheory.IsSepClosed

@[expose] public section


/-!
# Kummer exactness on a separable closure

The local field can be imperfect. Extracting an m-th root of a unit of
the separable closure uses only invertibility of m. The Hilbert 90
argument and the cochain correction are the same as in SelmerUnifiedKummer.
-/
noncomputable section
namespace GlobalProof.FF.Normalize
open NewProof NewProof.Moving.Number NewProof.Selmer.Unified
set_option maxRecDepth 9000
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 78000
variable {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  {m : ℕ} [NeZero m]

theorem unit_root [IsSepClosed E] (m : ℕ) [NeZero m] [NeZero (m : E)] (b : Eˣ) :
    ∃ d : Eˣ, d^m = b := by
  obtain ⟨a,ha⟩ := IsSepClosed.exists_pow_nat_eq b.val m
  have nz : a ≠ 0 := by
    intro e
    exact b.ne_zero (ha.symm.trans (by rw [e,zero_pow (NeZero.ne m)]))
  exact ⟨Units.mk0 a nz,Units.ext ((Units.val_pow_eq_pow_val _ _).trans ha)⟩

theorem adjust [IsSepClosed E] [NeZero (m : E)] (f : Gal(E/F) → Eˣ) (lc : IsLocallyConstant f)
    (hf : ∀ g h, ((g • f h) / f (g*h) * f g)^m = 1) :
    ∃ b : Gal(E/F) → Eˣ, IsLocallyConstant b ∧ (∀ g, b g ^ m = 1) ∧
      ∀ g h, (g • f h) / f (g*h) * f g = (g • b h) / b (g*h) * b g := by
  obtain ⟨d,hd⟩ := hilbert90 (fun g => f g ^ m) (lc.comp (fun a => a^m)) (powered f hf)
  obtain ⟨a,rfl⟩ := unit_root m d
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

variable {ζ : E} (hz : IsPrimitiveRoot ζ m)

theorem exactness [IsSepClosed E] [NeZero (m : E)] (ω : Gal(E/F) → (ZMod m)ˣ)
    (act : ∀ g, g ζ = ζ ^ (ω g).val.val) (c : Gal(E/F) → Gal(E/F) → ZMod m)
    (f : Gal(E/F) → Eˣ) (lc : IsLocallyConstant f)
    (eq : ∀ g h, (roots hz (c g h)).toMul = (g • f h) / f (g*h) * f g) :
    ∃ d : Gal(E/F) → ZMod m, IsLocallyConstant d ∧
      ∀ g h, (ω g).val * d h - d (g*h) + d g = c g h := by
  have hf (g h : Gal(E/F)) : ((g • f h) / f (g*h) * f g)^m = 1 := by
    rw [← eq]
    exact root_power hz _
  obtain ⟨b,cl,hb,he⟩ := adjust f lc hf
  let pick := Function.invFun (fun a => (roots hz a).toMul)
  let d := pick ∘ b
  have hd (g : Gal(E/F)) : (roots hz (d g)).toMul = b g :=
    Function.invFun_eq (extract_root hz _ (hb g))
  refine ⟨d,cl.comp pick,?_⟩
  intro g h
  apply roots_inj hz
  apply Additive.toMul.injective
  rw [map_add,map_sub,eq,he,← hd g,← hd h,← hd (g*h),act_roots hz g _ (act g)]
  rfl

#print axioms exactness
end GlobalProof.FF.Normalize
end
