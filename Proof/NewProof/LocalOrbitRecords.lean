module

public import NewProof.LocalOrbitAssembly
public import SurjectiveResidualRepresentation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
Isolated algebraic orbit calculations used in §4.1, adapted from the
earlier Lean sources below. Local section hashes refer to the original
files before namespace/import adjustments. No arithmetic input or
arithmetic application from these sources is imported here.
 - MainNumberFiveSecondTameFrames433.lean sha256 1bc1b041655e15b134dd3591b07c298ad89e7d83b51dd85220bd42571e039d89
-/
open LiftingCharZero LiftingCharZero.CHT LiftingCharZero.TameJordan TameJordanCentralizerDet

/- MainNumberFiveSecondTameFrames433.lean, lines 579–605 -/
/- Source port-4331/sources/FixedKernelActualLocalMultiplicityLift.lean  sha256 50af1330af7df81284a84bc00093412047730639b333e178d6c70fc200fc1af9 -/
noncomputable section
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 500000

namespace NewProof.Local.Orbit

open Ideal
  LiftingCharZero.TameJordan TameJordanCentralizerDet Matrix
open scoped MatrixGroups

variable {R k G V : Type*} [CommRing R] [Field k] [Group G]
variable [AddCommGroup V] [Module k V]
variable [TopologicalSpace R] [TopologicalSpace G] [TopologicalSpace (V ≃ₗ[k] V)]

/-- The tame multiplicity lifting property with the normal subgroup
fixed in the original Galois group and used in every open stabilizer. -/
def MultiplicityLiftsOnStabilizers (red : R →+* k) (θ : kˣ →* Rˣ) (N : Subgroup G)
    (hN : N.Normal) : Prop :=
  ∀ H : OpenSubgroup G,
    let M := N.comap H.toSubgroup.subtype
    letI : M.Normal := Subgroup.Normal.comap hN H.toSubgroup.subtype
    ∀ μ₀ : H.toSubgroup ⧸ M →* (V ≃ₗ[k] V), Continuous μ₀ →
      ∃ (n : ℕ) (m : Fin n → ℕ) (b : Module.Basis (Index m) k V) (μ : H.toSubgroup ⧸ M →* GL (Index m) R),
        Continuous μ ∧ (GeneralLinearGroup.map red).comp μ = (basisMatrixAut b).comp μ₀ ∧
        ∀ g, GeneralLinearGroup.det (μ g) = θ (LinearEquiv.det (μ₀ g))


end NewProof.Local.Orbit
end

/- MainNumberFiveSecondTameFrames433.lean, lines 1424–1627 -/
/- Source port-4331/sources/ActualLocalTameOrbitRecords433.lean  sha256 99edf1d7fb2b0669c34ca596f0a2808eb3475d6d994a38a48bb7a84f5893cc0b -/
noncomputable section
namespace NewProof.Local.Orbit

open LiftingCharZero.TameJordan TameJordanCentralizerDet Matrix
open scoped MatrixGroups

set_option Elab.async false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 600000

variable {R k G V : Type} [CommRing R] [Field k] [Group G]
variable [AddCommGroup V] [Module k V]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [TopologicalSpace R] [IsTopologicalRing R]
variable [TopologicalSpace (V ≃ₗ[k] V)] [DiscreteTopology (V ≃ₗ[k] V)]
variable (P : Subgroup G) [normalP : P.Normal] (ρ : G →* (V ≃ₗ[k] V))

local notation "A" => MonoidAlgebra k P
local notation "X" => Representation.asModule (constituentAsRepresentation (ρ.comp P.subtype))

/-- Splitting of the prime-to-p inertia action on its original simple submodules. -/
def OriginalInertiaHasScalarConstituents433 : Prop :=
  ∀ (S : Submodule A X), IsSimpleModule A S →
    let W := actualInertiaSubmodule P ρ S
    let τ := actualInertiaSubmoduleAction P ρ S
    ∀ F : Module.End k W, (∀ g x, F (τ g x) = τ g (F x)) →
      ∃ c : k, F = c • (LinearMap.id : Module.End k W)

/-- Exact input supplied by the normalized constituent extension on the
intertwiner stabilizer. The basis and residual extension are both recorded. -/
def IntegralConstituentExtensionsOnOriginalKernel433 (p : ℕ)
    (red : R →+* k) (θ : kˣ →* Rˣ) : Prop :=
  ∀ (W J : Type) [AddCommGroup W] [Module k W] [Fintype J] [DecidableEq J]
      [TopologicalSpace (W ≃ₗ[k] W)] [DiscreteTopology (W ≃ₗ[k] W)]
      (τ : P →* (W ≃ₗ[k] W)) [Fintype τ.range],
    let H := residualConstituentTypeStabilizer P τ
    ∀ (_ : IsOpen (H : Set G)) (b : Module.Basis J k W) (_ : J) (_ : Continuous τ)
      (_ : ¬ p ∣ Fintype.card τ.range)
      (_ : ∀ F : Module.End k W, (∀ g x, F (τ g x) = τ g (F x)) →
        ∃ c : k, F = c • (LinearMap.id : Module.End k W)),
      ∃ (L : H →* GL J R) (D : H →* (W ≃ₗ[k] W)), Continuous L ∧ Continuous D ∧
        D.comp (Subgroup.inclusion (le_residualConstituentTypeStabilizer P τ)) = τ ∧
        (GeneralLinearGroup.map red).comp L = (basisMatrixAut b).comp D ∧
        ∀ g, GeneralLinearGroup.det (L g) = θ (GeneralLinearGroup.det (basisMatrixAut b (D g)))

/-- Exact normalized tame lifting property for the multiplicity modules of
every open type stabilizer on the same original inertia kernel. -/
def IntegralMultiplicityExtensionsOnOriginalKernel433
    (red : R →+* k) (θ : kˣ →* Rˣ) : Prop :=
  ∀ (C : Type) [AddCommGroup C] [Module k C] [Module.Finite k C]
    [TopologicalSpace (C ≃ₗ[k] C)] [DiscreteTopology (C ≃ₗ[k] C)],
    MultiplicityLiftsOnStabilizers (V := C) red θ P normalP

omit [IsTopologicalGroup G] normalP in
private theorem continuousActualOriginalInertiaConstituent433
    (S : Submodule A X) (cρ : Continuous ρ)
    [TopologicalSpace (actualInertiaSubmodule P ρ S ≃ₗ[k] actualInertiaSubmodule P ρ S)]
    [DiscreteTopology (actualInertiaSubmodule P ρ S ≃ₗ[k] actualInertiaSubmodule P ρ S)] :
    Continuous (actualInertiaSubmoduleAction P ρ S) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  have h := (cρ.comp (continuous_subtype_val (p := (· ∈ P)))).continuousAt (x := g)
  rw [ContinuousAt, nhds_discrete (V ≃ₗ[k] V), Filter.tendsto_pure] at h
  rw [ContinuousAt, nhds_discrete (actualInertiaSubmodule P ρ S ≃ₗ[k]
    actualInertiaSubmodule P ρ S), Filter.tendsto_pure]
  filter_upwards [h] with g' hg
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun hg x.val

variable [Finite V] [Module.Finite k V]

/-- Construct all original integral orbit records for one arbitrary residual
representation from the two actual normalized-kernel arithmetic inputs. -/
theorem actualLocalTameOrbitRecordsFromOneNormalizedInertiaKernel433
    (p : ℕ) [CharP k p] (cρ : Continuous ρ) (primeToP : ¬ p ∣ Nat.card (ρ.comp P.subtype).range)
    (red : R →+* k) (θ : kˣ →* Rˣ)
    (scalar : OriginalInertiaHasScalarConstituents433 P ρ)
    (constituent : IntegralConstituentExtensionsOnOriginalKernel433 P p red θ)
    (multiplicity : IntegralMultiplicityExtensionsOnOriginalKernel433 P red θ) :
    ∃ (family : Finset (Submodule A X))
      (simple : ∀ a : family, IsSimpleModule A (a.val : Submodule A X))
      (independent : iSupIndep (fun a : family => a.val))
      (spans : (⨆ a : family, a.val) = ⊤),
      let M : family → Submodule A X := Subtype.val
      letI := actualConstituentTypeAction P ρ M simple independent spans
      ∀ a : family, Nonempty (OriginalOrbitIntegralLift ρ
        (originalOrbitComponent (G := G) (originalConstituentTypeSubmodule P ρ M)
          (@Quotient.mk _ (constituentTypeSetoid M) a)) red θ) := by
  classical
  obtain ⟨family,simple,independent,spans⟩ :=
    originalInertia_maschke_simple_decomposition ρ P p primeToP
  let M : family → Submodule A X := Subtype.val
  let _ := actualConstituentTypeAction P ρ M simple independent spans
  refine ⟨family,simple,independent,spans,?_⟩
  change ∀ a : family, Nonempty (OriginalOrbitIntegralLift ρ
    (originalOrbitComponent (G := G) (originalConstituentTypeSubmodule P ρ M)
      (@Quotient.mk _ (constituentTypeSetoid M) a)) red θ)
  intro a
  let t := @Quotient.mk _ (constituentTypeSetoid M) a
  let S := originalConstituentTypeSubmodule P ρ M
  let W := actualInertiaSubmodule P ρ (M a)
  let U := actualInertiaSubmodule P ρ (constituentTypeSummand M t)
  let τ := actualInertiaSubmoduleAction P ρ (M a)
  let σ := actualInertiaSubmoduleAction P ρ (constituentTypeSummand M t)
  let C := constituentMultiplicity τ σ
  let H := MulAction.stabilizer G t
  let H' := residualConstituentTypeStabilizer P τ
  have hH : IsOpen (H : Set G) :=
    actualConstituentTypeAction_stabilizer_open P ρ M simple independent spans cρ t
  have sameH : H = H' :=
    actualConstituentTypeAction_stabilizer_eq_intertwiner P ρ M simple independent spans a
  have hH' : IsOpen (H' : Set G) := sameH ▸ hH
  let hPH : P ≤ H := actualConstituentTypeAction_inertia_le P ρ M simple independent spans t
  let hPH' := le_residualConstituentTypeStabilizer P τ
  let pull : H →* H' := Subgroup.inclusion sameH.le
  have cPull : Continuous pull := continuous_subtype_val.subtype_mk _
  let : TopologicalSpace (W ≃ₗ[k] W) := ⊥
  let : DiscreteTopology (W ≃ₗ[k] W) := ⟨rfl⟩
  let : TopologicalSpace (S t ≃ₗ[k] S t) := ⊥
  let : DiscreteTopology (S t ≃ₗ[k] S t) := ⟨rfl⟩
  let : TopologicalSpace (C ≃ₗ[k] C) := ⊥
  let : DiscreteTopology (C ≃ₗ[k] C) := ⟨rfl⟩
  let : Finite W := Finite.of_injective (fun w : W => (w : V)) W.subtype_injective
  let : Finite U := Finite.of_injective (fun u : U => (u : V)) U.subtype_injective
  let : Finite (W →ₗ[k] U) :=
    Finite.of_injective (fun f : W →ₗ[k] U => (f : W → U)) DFunLike.coe_injective
  let : Finite C := Finite.of_injective (fun c : C => (c : W →ₗ[k] U)) Subtype.val_injective
  let : Module.Finite k W := Module.Finite.of_finite
  let : Module.Finite k C := Module.Finite.of_finite
  let : IsSimpleModule A (M a) := simple a
  let : Nontrivial (M a) := IsSimpleModule.nontrivial A (M a)
  let : Nontrivial (constituentAsRepresentation τ).asModule :=
    (actualInertiaSubmoduleGroupAlgebraEquiv P ρ (M a)).symm.injective.nontrivial
  let : Nontrivial W := (constituentAsRepresentation τ).asModuleEquiv.injective.nontrivial
  let : Finite (W ≃ₗ[k] W) :=
    Finite.of_injective (fun d : W ≃ₗ[k] W => (d : W → W)) LinearEquiv.coe_injective
  let : Fintype τ.range := Fintype.ofFinite τ.range
  have cτ : Continuous τ := continuousActualOriginalInertiaConstituent433 P ρ (M a) cρ
  have order : ¬ p ∣ Fintype.card τ.range := by
    rw [← Nat.card_eq_fintype_card]
    exact actual_inertia_constituent_image_card_prime_to P ρ (M a) p primeToP
  have schur := scalar (M a) (simple a)
  let D := Fin (Module.finrank k W)
  let d : Module.Basis D k W := Module.finBasis k W
  let i : D := ⟨0,Module.finrank_pos⟩
  obtain ⟨L',B',cL',cB',restrict',reduce',det'⟩ :=
    constituent W D τ hH' d i cτ order schur
  let L := L'.comp pull
  let B := B'.comp pull
  have restrict : B.comp (Subgroup.inclusion hPH) = τ := by
    have sameInclusion :
        pull.comp (Subgroup.inclusion hPH) = Subgroup.inclusion hPH' := by
      apply MonoidHom.ext
      intro x
      rfl
    change B'.comp (pull.comp (Subgroup.inclusion hPH)) = τ
    rw [sameInclusion,restrict']
  have reduce : (GeneralLinearGroup.map red).comp L = (basisMatrixAut d).comp B :=
    MonoidHom.ext fun g => DFunLike.congr_fun reduce' (pull g)
  have det (g : H) : GeneralLinearGroup.det (L g) = θ (GeneralLinearGroup.det (basisMatrixAut d (B g))) :=
    det' (pull g)
  let : Fintype (G ⧸ H) :=
    letI := actualConstituentTypeAction_coset_finite P ρ M simple independent spans t
    Fintype.ofFinite _
  let Hₒ : OpenSubgroup G := ⟨H,hH⟩
  have liftTame := multiplicity C Hₒ
  obtain ⟨n,m,orbit,frame,cOrbit,rOrbit,dOrbit⟩ :=
    lift_actual_constituent_orbit_from_tame_factors P ρ M simple independent spans a cρ red θ
      d B restrict (cB'.comp cPull) schur L (cL'.comp cPull) reduce det liftTame
  let ε := inducedSignCorrection (I := D × Index m) (actualInductionCosetFrame H) θ
  exact original_orbit_integral_lift_record ρ S
    (actualConstituentTypeAction_map P ρ M simple independent spans) t red θ ε
    (inducedSignCorrection_pow_two (actualInductionCosetFrame H) θ) orbit cOrbit frame rOrbit dOrbit

/-- Assemble the records back in the given original matrix frame. -/
theorem actualLocalTameLiftFromOneNormalizedInertiaKernel433
    (p : ℕ) [CharP k p] (cρ : Continuous ρ) (primeToP : ¬ p ∣ Nat.card (ρ.comp P.subtype).range)
    {J : Type} [Fintype J] [DecidableEq J] (b : Module.Basis J k V)
    (red : R →+* k) (sur : Function.Surjective red)
    (units : ∀ x, IsUnit (red x) → IsUnit x)
    (θ : kˣ →* Rˣ) (sectionθ : ∀ x, Units.map red.toMonoidHom (θ x) = x)
    (scalar : OriginalInertiaHasScalarConstituents433 P ρ)
    (constituent : IntegralConstituentExtensionsOnOriginalKernel433 P p red θ)
    (multiplicity : IntegralMultiplicityExtensionsOnOriginalKernel433 P red θ) :
    ∃ (L : G →* GL J R) (ε : G →* Rˣ), Continuous L ∧
      (GeneralLinearGroup.map red).comp L = (basisMatrixAut b).comp ρ ∧
      (∀ g, ε g ^ 2 = 1) ∧
      ∀ g, GeneralLinearGroup.det (L g) = ε g * θ (GeneralLinearGroup.det (basisMatrixAut b (ρ g))) := by
  obtain ⟨family,simple,independent,spans,records⟩ :=
    actualLocalTameOrbitRecordsFromOneNormalizedInertiaKernel433 P ρ p cρ primeToP red θ scalar
      constituent multiplicity
  exact assemble_actual_orbits_in_original_frame P ρ (fun a : family => a.val)
    simple independent spans b red sur units θ sectionθ records

end NewProof.Local.Orbit
end
