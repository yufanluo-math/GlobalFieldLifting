module

public import Unconditional.EulerLocalRoot
public import GroundTheory.ProfiniteCohomology.CartierDual

@[expose] public section


/-!
# Identification of the local Cartier dual

This proof works with arbitrary finite groups of coefficients killed by m.
Surjectivity follows pointwise from the description of m-torsion in
the units of the separable closure.
-/
noncomputable section
namespace GlobalProof.FF.Euler
open ValuativeRel GroundTheory.ProfCoh CategoryTheory
attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option maxRecDepth 12500
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 140000

variable {K : Type} [Field K] {a : Point K} {F E : Type}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [Algebra F E] [IsSepClosure F E] (C : LocalComparison a F E)
    {m : ℕ} (hm : (m : 𝓀[F]) ≠ 0)
local notation "μ" => Additive (rootsOfUnity m (AlgebraicClosure K))
variable (A B : Rep.{0} (ULift.{0} ℤ) Gal(E/F))
variable (i : (↥B) ≃+ ((↥A) →+ Additive (rootsOfUnity m (AlgebraicClosure K))))
    (act : ∀ (g : Gal(E/F)) (x : A) (y : B), i (B.ρ g y) x =
      rootMap m (C.e g).val (i y (A.ρ g⁻¹ x)))

def pullUnits : B →+ cartierDual F E A :=
  (uliftIntLinearEquivAddHom A (galUnits.{0} F E)).symm.toAddMonoidHom.comp
    ((AddMonoidHom.compHom (roots C hm)).comp i.toAddMonoidHom)

theorem pullUnits_apply (x : A) (y : B) :
    (pullUnits C hm A B i y : A →ₗ[ULift.{0} ℤ] (galUnits.{0} F E)) x = roots C hm (i y x) := rfl

def cartierMap : B ⟶ cartierDual F E A := by
  refine Rep.ofHom ⟨(uliftIntLinearEquivAddHom B (cartierDual F E A)).symm
    (pullUnits C hm A B i), fun g => LinearMap.ext fun y => LinearMap.ext fun x => ?_⟩
  change roots C hm (i (B.ρ g y) x) = ((galUnits.{0} F E)).ρ g (roots C hm (i y (A.ρ g⁻¹ x)))
  rw [act,roots_act]

theorem pullUnits_bijective (kill : ∀ x : A, m • x = 0) :
    Function.Bijective (pullUnits C hm A B i) := by
  constructor
  · intro y z h
    apply i.injective
    apply AddMonoidHom.ext
    intro x
    apply roots_inj C hm
    exact congrArg (fun f : cartierDual F E A => (f : A →ₗ[ULift.{0} ℤ] (galUnits.{0} F E)) x) h
  · intro f
    let w : A →+ (galUnits.{0} F E) := uliftIntLinearEquivAddHom A (galUnits.{0} F E) f
    have hw (x : A) : m • w x = 0 := by rw [← map_nsmul,kill,map_zero]
    choose u hu using fun x => roots_range C hm (w x) (hw x)
    let v : A →+ μ := AddMonoidHom.mk' u (fun x y => roots_inj C hm (by
      rw [map_add,hu,hu,hu,map_add]))
    obtain ⟨y,hy⟩ := i.surjective v
    refine ⟨y, LinearMap.ext fun x => ?_⟩
    change roots C hm (i y x) = w x
    rw [hy]
    exact hu x

def cartierIso (kill : ∀ x : A, m • x = 0) : B ≅ cartierDual F E A :=
  Rep.isoOfBijective (cartierMap C hm A B i act) (pullUnits_bijective C hm A B i kill)

theorem cartierIso_apply (kill : ∀ x : A, m • x = 0) (x : A) (y : B) :
    ((cartierIso C hm A B i act kill).hom.hom y : A →ₗ[ULift.{0} ℤ] (galUnits.{0} F E)) x =
      roots C hm (i y x) := rfl

#print axioms cartierIso
#print axioms cartierIso_apply
end GlobalProof.FF.Euler
end
