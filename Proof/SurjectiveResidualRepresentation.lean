module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section


noncomputable section
set_option maxHeartbeats 9200000
set_option synthInstance.maxHeartbeats 650000

namespace LiftingCharZero.CHT

variable {k G H V : Type*} [Field k] [Group G] [Group H]
variable [AddCommGroup V] [Module k V]

/-- The actual group-algebra map of a surjective homomorphism of groups
is surjective, by pushing finitely supported coefficients through any
set-theoretic section of that homomorphism. -/
theorem groupAlgebra_mapDomain_surjective (f : G →* H) (hf : Function.Surjective f) :
    Function.Surjective (MonoidAlgebra.mapDomainAlgHom k k f) := by
  obtain ⟨s, hs⟩ := hf.hasRightInverse
  intro x
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.mapDomain s x.coeff), ?_⟩
  apply MonoidAlgebra.coeff_injective
  change Finsupp.mapDomain f (Finsupp.mapDomain s x.coeff) = x.coeff
  rw [← Finsupp.mapDomain_comp, show (f : G → H) ∘ s = id from funext hs, Finsupp.mapDomain_id]

/-- The original vector-space identification after pulling an action
back along a group homomorphism is semilinear for the actual
group-algebra map. -/
def groupAlgebraPullbackSemilinear (f : G →* H) (ρ : Representation k H V) :
    Representation.asModule (ρ.comp f) →ₛₗ[(MonoidAlgebra.mapDomainAlgHom k k f).toRingHom] ρ.asModule := by
  let ρ' : Representation k G V := ρ.comp f
  let D := MonoidAlgebra.mapDomainAlgHom k k f
  have hD : ρ'.asAlgebraHom = ρ.asAlgebraHom.comp D := by
    apply MonoidAlgebra.algHom_ext
    · intro g
      change ρ'.asAlgebraHom (MonoidAlgebra.of k G g) = (ρ.asAlgebraHom.comp D) (MonoidAlgebra.of k G g)
      rw [AlgHom.comp_apply, Representation.asAlgebraHom_of]
      have hmap : D (MonoidAlgebra.of k G g) = MonoidAlgebra.of k H (f g) := by
        apply MonoidAlgebra.coeff_injective
        change Finsupp.mapDomain f (Finsupp.single g (1 : k)) = Finsupp.single (f g) 1
        exact Finsupp.mapDomain_single
      rw [hmap, Representation.asAlgebraHom_of]
      rfl
    · apply AlgHom.ext
      intro r
      change ρ'.asAlgebraHom (algebraMap k (MonoidAlgebra k G) r) =
        (ρ.asAlgebraHom.comp D) (algebraMap k (MonoidAlgebra k G) r)
      exact (ρ'.asAlgebraHom.commutes r).trans ((ρ.asAlgebraHom.comp D).commutes r).symm
  exact
    { toFun := fun x => ρ.asModuleEquiv.symm (ρ'.asModuleEquiv x)
      map_add' := by intro x y; rw [map_add, map_add]
      map_smul' := fun a x => by
        apply ρ.asModuleEquiv.injective
        rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
          Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, hD]
        rfl }

theorem groupAlgebraPullbackSemilinear_bijective (f : G →* H) (ρ : Representation k H V) :
    Function.Bijective (groupAlgebraPullbackSemilinear f ρ) :=
  ρ.asModuleEquiv.symm.bijective.comp (Representation.asModuleEquiv (ρ.comp f)).bijective

/-- Pullback along an actual surjective homomorphism preserves and
reflects simplicity. This applies both to the projection to the finite
matrix image of inertia and to actual conjugation on normal inertia. -/
theorem simpleRepresentation_iff_of_surjective (f : G →* H) (hf : Function.Surjective f)
    (ρ : Representation k H V) :
    IsSimpleModule (MonoidAlgebra k G) (Representation.asModule (ρ.comp f)) ↔
      IsSimpleModule (MonoidAlgebra k H) ρ.asModule := by
  let : RingHomSurjective (MonoidAlgebra.mapDomainAlgHom k k f).toRingHom :=
    ⟨groupAlgebra_mapDomain_surjective f hf⟩
  exact (groupAlgebraPullbackSemilinear f ρ).isSimpleModule_iff_of_bijective
    (groupAlgebraPullbackSemilinear_bijective f ρ)

/-- The actual group-algebra modules before and after passing to a
surjective quotient have exactly the same submodule lattice. -/
def groupAlgebraPullbackSubmoduleOrderIso (f : G →* H) (hf : Function.Surjective f)
    (ρ : Representation k H V) :
    Submodule (MonoidAlgebra k G) (Representation.asModule (ρ.comp f)) ≃o
      Submodule (MonoidAlgebra k H) ρ.asModule :=
  letI : RingHomSurjective (MonoidAlgebra.mapDomainAlgHom k k f).toRingHom :=
    ⟨groupAlgebra_mapDomain_surjective f hf⟩
  Submodule.orderIsoMapComapOfBijective (groupAlgebraPullbackSemilinear f ρ)
    (groupAlgebraPullbackSemilinear_bijective f ρ)

theorem semisimpleRepresentation_pullback_of_surjective
    (f : G →* H) (hf : Function.Surjective f) (ρ : Representation k H V)
    [IsSemisimpleModule (MonoidAlgebra k H) ρ.asModule] :
    IsSemisimpleModule (MonoidAlgebra k G) (Representation.asModule (ρ.comp f)) :=
  (isSemisimpleModule_iff _ _).mpr (groupAlgebraPullbackSubmoduleOrderIso f hf ρ).symm.complementedLattice

#print axioms groupAlgebra_mapDomain_surjective
#print axioms simpleRepresentation_iff_of_surjective
#print axioms groupAlgebraPullbackSubmoduleOrderIso
#print axioms semisimpleRepresentation_pullback_of_surjective

end LiftingCharZero.CHT
