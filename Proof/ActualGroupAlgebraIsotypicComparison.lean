module

public import ConstituentMultiplicityAction
public import SimpleTypeIsotypicSpan
public import Mathlib.RepresentationTheory.Basic

@[expose] public section


noncomputable section
set_option maxHeartbeats 4200000

namespace LiftingCharZero.CHT

variable {k G W V : Type*} [Field k] [Group G]
variable [AddCommGroup W] [AddCommGroup V] [Module k W] [Module k V]

/-- Regard the original linear automorphism action as a Mathlib
representation, with the same action on each vector. -/
def constituentAsRepresentation {X : Type*} [AddCommGroup X] [Module k X]
    (ρ : G →* (X ≃ₗ[k] X)) : Representation k G X := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ

variable (τ : G →* (W ≃ₗ[k] W)) (ρ : G →* (V ≃ₗ[k] V))

local notation "A" => MonoidAlgebra k G
local notation "U" => Representation.asModule (constituentAsRepresentation τ)
local notation "X" => Representation.asModule (constituentAsRepresentation ρ)
local notation "eU" => Representation.asModuleEquiv (constituentAsRepresentation τ)
local notation "eX" => Representation.asModuleEquiv (constituentAsRepresentation ρ)

/-- An actual equivariant linear map induces a genuine group-algebra
linear map between the original representation modules. -/
def constituentGroupAlgebraHom (f : constituentMultiplicity τ ρ) : U →ₗ[A] X where
  toFun x := (eX).symm (f.1 (eU x))
  map_add' x y := by simp
  map_smul' r x := by
    apply (eX).injective
    simp only [RingHom.id_apply, Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      simp only [Representation.asAlgebraHom_of]
      exact f.2 g (eU x)
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, ha, hb]
    | smul a b hb =>
      simp only [map_smul, LinearMap.smul_apply, hb]

/-- A group-algebra linear map is an actual equivariant linear map
between the original vector spaces. -/
def constituentHomOfGroupAlgebra (f : U →ₗ[A] X) : constituentMultiplicity τ ρ :=
  ⟨{ toFun := fun x => eX (f ((eU).symm x))
     map_add' := fun x y => by simp
     map_smul' := fun a x => by
       change eX (f ((eU).symm (a • x))) = a • eX (f ((eU).symm x))
       rw [Representation.asModuleEquiv_symm_map_smul, f.map_smul]
       have ha := congrArg eX (Representation.asModuleEquiv_symm_map_smul
         (ρ := constituentAsRepresentation ρ) a (eX (f ((eU).symm x))))
       simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] using ha.symm }, fun g x => by
      change eX (f ((eU).symm ((constituentAsRepresentation τ) g x))) =
        (constituentAsRepresentation ρ) g (eX (f ((eU).symm x)))
      rw [Representation.asModuleEquiv_symm_map_rho, f.map_smul, Representation.asModuleEquiv_map_smul,
        Representation.asAlgebraHom_of]⟩

/-- The concrete residual isotypic span defined by equivariant images
is the group-algebra isotypic span in the original vector coordinates. -/
theorem constituentHomSpan_groupAlgebra_eq :
    (⨆ f : constituentMultiplicity τ ρ, LinearMap.range f.1) =
      ((simpleTypeHomSpan A X U).restrictScalars k).map (eX).toLinearMap := by
  apply le_antisymm
  · apply iSup_le
    intro f
    rintro _ ⟨w, rfl⟩
    let F := constituentGroupAlgebraHom τ ρ f
    have hF : F ((eU).symm w) ∈ simpleTypeHomSpan A X U :=
      Submodule.mem_iSup_of_mem F ⟨(eU).symm w, rfl⟩
    refine ⟨F ((eU).symm w), hF, ?_⟩
    change eX ((eX).symm (f.1 (eU ((eU).symm w)))) = f.1 w
    rw [(eX).apply_symm_apply, (eU).apply_symm_apply]
  · let M : Submodule k V := ⨆ f : constituentMultiplicity τ ρ, LinearMap.range f.1
    have hm (g : G) (v : V) (hv : v ∈ M) : ρ g v ∈ M := by
      suffices h : M.map (ρ g).toLinearMap ≤ M from h ⟨v, hv, rfl⟩
      change (Submodule.map (ρ g).toLinearMap (⨆ f : constituentMultiplicity τ ρ, LinearMap.range f.1)) ≤ M
      rw [Submodule.map_iSup]
      refine iSup_le fun f => ?_
      rintro _ ⟨x, ⟨w, rfl⟩, rfl⟩
      have hw : f.1 (τ g w) ∈ M := Submodule.mem_iSup_of_mem f ⟨τ g w, rfl⟩
      exact f.2 g w ▸ hw
    let N : Submodule A X :=
      { carrier := eX ⁻¹' (M : Set V)
        zero_mem' := by change eX 0 ∈ M; rw [map_zero]; exact M.zero_mem
        add_mem' := by
          intro a b ha hb
          change eX (a + b) ∈ M
          rw [map_add]
          exact M.add_mem ha hb
        smul_mem' := by
          intro r x hx
          change eX (r • x) ∈ M
          rw [Representation.asModuleEquiv_map_smul]
          induction r using MonoidAlgebra.induction_on with
          | of g =>
            rw [Representation.asAlgebraHom_of]
            exact hm g (eX x) hx
          | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact M.add_mem ha hb
          | smul a b hb => rw [map_smul, LinearMap.smul_apply]; exact M.smul_mem a hb }
    have hN : simpleTypeHomSpan A X U ≤ N := by
      apply iSup_le
      intro f
      rintro _ ⟨w, rfl⟩
      let F := constituentHomOfGroupAlgebra τ ρ f
      change eX (f w) ∈ M
      have hw : F.1 (eU w) ∈ M := Submodule.mem_iSup_of_mem F ⟨eU w, rfl⟩
      change eX (f ((eU).symm (eU w))) ∈ M at hw
      rwa [(eU).symm_apply_apply] at hw
    rintro _ ⟨x, hx, rfl⟩
    exact hN hx

#print axioms constituentGroupAlgebraHom
#print axioms constituentHomOfGroupAlgebra
#print axioms constituentHomSpan_groupAlgebra_eq

end LiftingCharZero.CHT
