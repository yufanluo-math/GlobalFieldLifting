module

public import NewProof.SelmerEulerCharacter
public import Mathlib.Algebra.Module.CharacterModule

@[expose] public section


/-! Extending and factoring additive characters. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Selmer
set_option Elab.async false
set_option maxHeartbeats 480000

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

theorem additive_lift (i : A →+ B) (hi : Function.Surjective i)
    (f : A →+ C) (h : ∀ x, i x = 0 → f x = 0) :
    ∃ t : B →+ C, ∀ x, t (i x) = f x := by
  have hker : i.ker ≤ f.ker := fun x hx => h x hx
  let t := i.liftOfSurjective hi ⟨f,hker⟩
  have e : t.comp i = f := AddMonoidHom.liftOfRightInverse_comp _ _ _ _
  exact ⟨t,fun x => DFunLike.congr_fun e x⟩

theorem character_lift (i : A →+ B) (f : A →+ RationalCircle) (h : ∀ x, i x = 0 → f x = 0) :
    ∃ t : B →+ RationalCircle, ∀ x, t (i x) = f x := by
  obtain ⟨u,hu⟩ := additive_lift i.rangeRestrict i.rangeRestrict_surjective f
    (fun x hx => h x (congrArg Subtype.val hx))
  obtain ⟨t,ht⟩ := CharacterModule.dual_surjective_of_injective
    i.range.subtype.toIntLinearMap Subtype.val_injective u
  exact ⟨t,fun x => (DFunLike.congr_fun ht (i.rangeRestrict x)).trans (hu x)⟩

theorem pairing_lift {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (q : A →+ X) (s : B →+ Y) (hq : Function.Surjective q) (hs : Function.Surjective s)
    (P : A →+ B →+ C) (left : ∀ x, q x = 0 → ∀ y, P x y = 0)
    (right : ∀ y, s y = 0 → ∀ x, P x y = 0) :
    ∃ t : X →+ Y →+ C, ∀ x y, t (q x) (s y) = P x y := by
  obtain ⟨F,hF⟩ := additive_lift q hq P (fun x hx => AddMonoidHom.ext (left x hx))
  have hk (y : B) (hy : s y = 0) : F.flip y = 0 := by
    apply AddMonoidHom.ext
    intro z
    obtain ⟨x,rfl⟩ := hq z
    change F (q x) y = 0
    rw [hF,right y hy]
  obtain ⟨G,hG⟩ := additive_lift s hs F.flip hk
  refine ⟨G.flip,fun x y => ?_⟩
  exact (DFunLike.congr_fun (hG y) (q x)).trans (DFunLike.congr_fun (hF x) y)

#print axioms pairing_lift
#print axioms character_lift
end GlobalProof.FF.Brauer
end
