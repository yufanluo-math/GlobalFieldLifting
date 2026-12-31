module

public import NewProof.SelmerUnifiedKummerFactor

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Injectivity of the Kummer map on H² at all positive exponents

The argument works over an arbitrary field with a Galois algebraic
closure. Real, complex, dyadic and other nonarchimedean completions
are special cases.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NewProof.Moving.Number
set_option maxRecDepth 7500
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 75000
variable {F E : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  {m : ℕ} [NeZero m] {ζ : E} (hz : IsPrimitiveRoot ζ m)


lemma root_power (x : ZMod m) : (roots hz x).toMul^m = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,roots_val,pow_right_comm,hz.pow_eq_one,one_pow]
  rfl

theorem extract_root (b : Eˣ) (h : b^m = 1) : ∃ a, (roots hz a).toMul = b := by
  have hb : b.val ^ m = 1 := by rw [← Units.val_pow_eq_pow_val,h,Units.val_one]
  obtain ⟨i,_,hi⟩ := hz.eq_pow_of_pow_eq_one hb
  exact ⟨(i : ZMod m),Units.ext ((roots_cast hz i).trans hi)⟩

theorem kummer_exact [IsAlgClosed E] (ω : Gal(E/F) → (ZMod m)ˣ)
    (act : ∀ g, g ζ = ζ ^ (ω g).val.val) (c : Gal(E/F) → Gal(E/F) → ZMod m)
    (f : Gal(E/F) → Eˣ) (lc : IsLocallyConstant f)
    (eq : ∀ g h, (roots hz (c g h)).toMul = (g • f h) / f (g*h) * f g) :
    ∃ d : Gal(E/F) → ZMod m, IsLocallyConstant d ∧
      ∀ g h, (ω g).val * d h - d (g*h) + d g = c g h := by
  have hf (g h : Gal(E/F)) : ((g • f h) / f (g*h) * f g)^m = 1 := by
    rw [← eq]
    exact root_power hz _
  obtain ⟨b,cl,hb,he⟩ := adjust_factor f lc hf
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

#print axioms kummer_exact
end NewProof.Selmer.Unified
