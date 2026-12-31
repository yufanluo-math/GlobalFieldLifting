module

public import NewProof.SelmerUnifiedKummer
public import GroundTheory.Brauer.BaseChangeRestriction
public import GlobalProof.CompactGalois

@[expose] public section


/-!
# Injectivity of Kummer in degree two over imperfect fields

Use Hilbert 90 over the perfect closure. Restriction of scalars onto
the original absolute group lets us correct the given cochain directly.
The cochain need not take values in the separable closure.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof.Moving.Number NewProof.Selmer.Unified
set_option maxHeartbeats 1150000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 115000
set_option Elab.async false

variable {F E : Type} [Field F] [Field E] [Algebra F E] [IsAlgClosure F E]
  {m : ℕ} [NeZero m] {ζ : E} (hz : IsPrimitiveRoot ζ m)
local notation "G" => Gal(E/F)

theorem closure_hilbert90 (c : G → Eˣ) (lc : IsLocallyConstant c)
    (h : ∀ g s, c (g*s) = c g * (g • c s)) :
    ∃ u : Eˣ, ∀ g, c g = g • u / u := by
  let P := perfectClosure F E
  letI : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  letI : IsGalois P E := IsGalois.mk
  let r : Gal(E/P) →* G := AlgEquiv.restrictScalarsHom F
  have onto : Function.Surjective r := by
    intro a
    have fg : a.toAlgHom.comp P.val = P.val := Subsingleton.elim _ _
    have fixed : ∀ x : P, a.toRingEquiv (algebraMap P E x) =
        algebraMap P E x := fun x => DFunLike.congr_fun fg x
    exact ⟨AlgEquiv.ofRingEquiv fixed,rfl⟩
  obtain ⟨u,hu⟩ := hilbert90 (c ∘ r)
    (lc.comp_continuous (GroundTheory.Brauer.continuous_restrictScalarsHom P))
    (fun g s => by rw [Function.comp_apply,map_mul]; exact h (r g) (r s))
  refine ⟨u,?_⟩
  intro g
  obtain ⟨g,rfl⟩ := onto g
  exact hu g

theorem adjust_closure (f : G → Eˣ) (lc : IsLocallyConstant f)
    (hf : ∀ g h, ((g • f h) / f (g*h) * f g)^m = 1) :
    ∃ b : G → Eˣ, IsLocallyConstant b ∧ (∀ g, b g ^ m = 1) ∧
      ∀ g h, (g • f h) / f (g*h) * f g = (g • b h) / b (g*h) * b g := by
  letI : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  obtain ⟨d,hd⟩ := closure_hilbert90 (fun g => f g ^ m) (lc.comp (fun a => a^m)) (powered f hf)
  obtain ⟨a,rfl⟩ := unit_power m d
  let b := fun g => f g / (g • a / a)
  have orbit : IsLocallyConstant (fun g : G => g • a) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(gal_eval_lc F a.val).eventually_eq g] with t ht
    exact Units.ext ht
  have cl : IsLocallyConstant b := lc.div (orbit.div (IsLocallyConstant.const a))
  refine ⟨b,cl,?_,?_⟩
  · intro g
    change (f g / (g • a / a))^m = 1
    rw [div_pow,div_pow,hd,smul_pow',div_self']
  · intro g h
    unfold b
    rw [smul_div',smul_div',mul_smul]
    exact (cancel_factor _ _ _ _ _ _).symm

theorem kummer_exact_closure (ω : G → (ZMod m)ˣ)
    (act : ∀ g, g ζ = ζ ^ (ω g).val.val) (c : G → G → ZMod m)
    (f : G → Eˣ) (lc : IsLocallyConstant f)
    (eq : ∀ g h, (roots hz (c g h)).toMul = (g • f h) / f (g*h) * f g) :
    ∃ d : G → ZMod m, IsLocallyConstant d ∧
      ∀ g h, (ω g).val * d h - d (g*h) + d g = c g h := by
  have hf (g h : G) : ((g • f h) / f (g*h) * f g)^m = 1 := by
    rw [← eq]
    exact root_power hz _
  obtain ⟨b,cl,hb,he⟩ := adjust_closure f lc hf
  let pick := Function.invFun (fun a => (roots hz a).toMul)
  let d := pick ∘ b
  have hd (g : G) : (roots hz (d g)).toMul = b g :=
    Function.invFun_eq (extract_root hz _ (hb g))
  refine ⟨d,cl.comp pick,?_⟩
  intro g h
  apply roots_inj hz
  apply Additive.toMul.injective
  rw [map_add,map_sub,eq,he,← hd g,← hd h,← hd (g*h),act_roots hz g _ (act g)]
  rfl

#print axioms kummer_exact_closure
end GlobalProof.FF.Kummer
end
