module

public import NewProof.LocalOrbitTensor
public import AssembleOriginalOrbitLifts
public import IntegralResidualFrameConjugation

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

/- MainNumberFiveSecondTameFrames433.lean, lines 1081–1423 -/
/- Source port-4331/sources/AssembleActualConstituentOrbits.lean  sha256 fe55e5872510ae98ac0309028f2839566f79c8ca60d32c084d0c516e09f110c1 -/
noncomputable section
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 400000

namespace NewProof.Local.Orbit

open Matrix
open scoped BigOperators MatrixGroups

variable {R k G I V : Type*} [CommRing R] [Field k] [Group G] [AddCommGroup V] [Module k V]
variable (P : Subgroup G) [P.Normal] (ρ : G →* (V ≃ₗ[k] V)) [Fintype I]
variable (M : I → Submodule (MonoidAlgebra k P)
  (Representation.asModule (constituentAsRepresentation (ρ.comp P.subtype))))
variable (hS : ∀ a : I, IsSimpleModule (MonoidAlgebra k P) (M a))
variable (hi : iSupIndep M) (ht : iSup M = ⊤)

local notation "T" => Quotient (constituentTypeSetoid M)

/-- The original orbit index is finite because it is a quotient of the
finite family of original simple summands. -/
theorem actualConstituentTypeOrbits_finite :
    letI := actualConstituentTypeAction P ρ M hS hi ht
    Finite (MulAction.orbitRel.Quotient G T) := by
  let _ := actualConstituentTypeAction P ρ M hS hi ht
  let : Finite T := Finite.of_surjective (Quotient.mk (constituentTypeSetoid M)) Quotient.mk_surjective
  exact Finite.of_surjective Quotient.mk'' Quotient.mk''_surjective

variable [TopologicalSpace R] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A conditional original-group lift assembled over the literal
quotient by the actual action on original inertia types. The
independence and spanning of the orbit components are derived from the
actual Maschke family. -/
theorem assemble_actual_constituent_orbit_lifts (red : R →+* k) (θ : kˣ →* Rˣ) :
    letI := actualConstituentTypeAction P ρ M hS hi ht
    let O := MulAction.orbitRel.Quotient G T
    let U := originalOrbitSummand (G := G) (originalConstituentTypeSubmodule P ρ M)
    ∀ [Fintype O] [DecidableEq O] (D : O → Type*) [∀ o, Fintype (D o)] [∀ o, DecidableEq (D o)]
      (Lift : ∀ o, G →* GL (D o) R) (_ : ∀ o, Continuous (Lift o))
      (e : ∀ o, (D o → k) ≃ₗ[k] U o)
      (_ : ∀ o g x, (e o ((GeneralLinearGroup.map red (Lift o g)).val *ᵥ x)).val = ρ g (e o x).val)
      (ε : O → G → Rˣ)
      (_ : ∀ o g, GeneralLinearGroup.det (Lift o g) =
        ε o g * θ (GeneralLinearGroup.det (GeneralLinearGroup.map red (Lift o g)))),
    ∃ (L : G →* GL (Σ o, D o) R) (E : ((Σ o, D o) → k) ≃ₗ[k] V),
      Continuous L ∧
      (∀ g x, E ((GeneralLinearGroup.map red (L g)).val *ᵥ x) = ρ g (E x)) ∧
      ∀ g, GeneralLinearGroup.det (L g) = (∏ o, ε o g) * θ (LinearEquiv.det (ρ g)) := by
  intro O U fO eO D fD eD Lift cLift e hE ε hdet
  obtain ⟨hD, hT, _⟩ := actualConstituentTypeOrbits_direct P ρ M hS hi ht
  exact assemble_original_orbit_lifts D ρ U hD hT red θ Lift cLift e hE ε hdet


end NewProof.Local.Orbit
end

/- Source port-4331/sources/AssembleActualOrbitRepresentatives.lean  sha256 794cb581d4c316b0593643ed5ab40e31ab0127137270a63163f43194d97d143a -/
noncomputable section
set_option maxHeartbeats 9600000
set_option synthInstance.maxHeartbeats 450000

namespace NewProof.Local.Orbit

open Matrix
open scoped BigOperators MatrixGroups

universe u
variable {R k G I V : Type u} [CommRing R] [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [Fintype I]
variable [TopologicalSpace R] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The integral lift attached to an actual original residual block,
including its finite matrix coordinates and determinant correction. -/
structure OriginalOrbitIntegralLift (ρ : G →* (V ≃ₗ[k] V)) (U : Submodule k V)
    (red : R →+* k) (θ : kˣ →* Rˣ) where
  Index : Type u
  [finiteIndex : Fintype Index]
  [decidableIndex : DecidableEq Index]
  lift : G →* GL Index R
  frame : (Index → k) ≃ₗ[k] U
  correction : G →* Rˣ
  continuous : Continuous lift
  reduction : ∀ g x, (frame ((GeneralLinearGroup.map red (lift g)).val *ᵥ x)).val =
    ρ g (frame x).val
  quadratic : ∀ g, correction g ^ 2 = 1
  determinant : ∀ g, GeneralLinearGroup.det (lift g) =
    correction g * θ (GeneralLinearGroup.det (GeneralLinearGroup.map red (lift g)))

variable (P : Subgroup G) [P.Normal] (ρ : G →* (V ≃ₗ[k] V))
variable (M : I → Submodule (MonoidAlgebra k P)
  (Representation.asModule (constituentAsRepresentation (ρ.comp P.subtype))))

local notation "T" => Quotient (constituentTypeSetoid M)
local notation "cl" => fun a : I => @Quotient.mk _ (constituentTypeSetoid M) a

/-- Choose one original constituent from each actual orbit and assemble
its integral orbit lift. The product of the original quadratic block
corrections is the determinant correction of the whole original action. -/
theorem assemble_actual_orbit_representatives
    (hS : ∀ a : I, IsSimpleModule (MonoidAlgebra k P) (M a))
    (hi : iSupIndep M) (ht : iSup M = ⊤) (red : R →+* k) (θ : kˣ →* Rˣ) :
    letI := actualConstituentTypeAction P ρ M hS hi ht
    let S := originalConstituentTypeSubmodule P ρ M
    (∀ a : I, Nonempty (OriginalOrbitIntegralLift ρ (originalOrbitComponent (G := G) S (cl a)) red θ)) →
    ∃ (D : Type u) (fD : Fintype D) (eD : DecidableEq D),
      letI : Fintype D := fD
      letI : DecidableEq D := eD
      ∃ (L : G →* GL D R) (e : (D → k) ≃ₗ[k] V) (ε : G →* Rˣ),
      Continuous L ∧
      (∀ g x, e ((GeneralLinearGroup.map red (L g)).val *ᵥ x) = ρ g (e x)) ∧
      (∀ g, ε g ^ 2 = 1) ∧
      ∀ g, GeneralLinearGroup.det (L g) = ε g * θ (LinearEquiv.det (ρ g)) := by
  classical
  intro S hL
  let _ := actualConstituentTypeAction P ρ M hS hi ht
  let O := MulAction.orbitRel.Quotient G T
  let U := originalOrbitSummand (G := G) S
  have hO : Finite O := actualConstituentTypeOrbits_finite P ρ M hS hi ht
  let : Fintype O := Fintype.ofFinite O
  have hx (o : O) : Nonempty (OriginalOrbitIntegralLift ρ (U o) red θ) := by
    obtain ⟨t,rfl⟩ := Quotient.mk''_surjective o
    obtain ⟨a,rfl⟩ := Quotient.exists_rep t
    exact hL a
  let data (o : O) := Classical.choice (hx o)
  let D (o : O) := (data o).Index
  let : ∀ o, Fintype (D o) := fun o => (data o).finiteIndex
  let : ∀ o, DecidableEq (D o) := fun o => (data o).decidableIndex
  let ε : G →* Rˣ := ∏ o, (data o).correction
  have hε (g : G) : ε g ^ 2 = 1 := by
    rw [show ε g = ∏ o, (data o).correction g from MonoidHom.finsetProd_apply _ _ _,
      ← Finset.prod_pow]
    exact Finset.prod_eq_one (fun o _ => (data o).quadratic g)
  obtain ⟨L, E, cL, hE, dL⟩ :=
    assemble_actual_constituent_orbit_lifts P ρ M hS hi ht red θ D (fun o => (data o).lift)
      (fun o => (data o).continuous) (fun o => (data o).frame)
      (fun o => (data o).reduction) (fun o g => (data o).correction g) (fun o => (data o).determinant)
  let fD : Fintype (Σ o, D o) := inferInstance
  let eD : DecidableEq (Σ o, D o) := inferInstance
  refine ⟨Σ o, D o, fD, eD, L, E, ε, cL, hE, hε, fun g => ?_⟩
  simpa only [ε, MonoidHom.finsetProd_apply] using dL g


end NewProof.Local.Orbit
end

/- Source port-4331/sources/OriginalOrbitLiftRecord.lean  sha256 279338dc09623a5e3ee390516c8801b03b1d871e35de28bd9ab4868b0d4c901d -/
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 500000

namespace NewProof.Local.Orbit

open Matrix LiftingCharZero.TameJordan
open scoped MatrixGroups

universe u

variable {R k G V I T J : Type u} [CommRing R] [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [MulAction G T]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [TopologicalSpace G] [TopologicalSpace R]

/-- An original orbit lift produced by tensor induction supplies the
record needed for assembly. The exact determinant of its residual
matrix equals the determinant of the original orbit action. -/
theorem original_orbit_integral_lift_record
    (ρ : G →* (V ≃ₗ[k] V)) (S : T → Submodule k V)
    (hTransport : ∀ g t, (S t).map (ρ g).toLinearMap = S (g • t))
    (t : T) (red : R →+* k) (θ : kˣ →* Rˣ)
    (ε : G →* Rˣ) (hε : ∀ g, ε g ^ 2 = 1)
    (L : G →* GL (I × J) R) (cL : Continuous L)
    (E : ((I × J) → k) ≃ₗ[k] originalOrbitComponent (G := G) S t)
    (hE : ∀ g x, (E ((GeneralLinearGroup.map red (L g)).val *ᵥ x)).val = ρ g (E x).val)
    (hDet : ∀ g, GeneralLinearGroup.det (L g) = ε g *
      θ (LinearEquiv.det (originalOrbitComponentAction ρ S hTransport t g))) :
    Nonempty (OriginalOrbitIntegralLift ρ (originalOrbitComponent (G := G) S t) red θ) := by
  refine ⟨⟨I × J, L, E, ε, cL, hE, hε, fun g => ?_⟩⟩
  have hd₀ : GeneralLinearGroup.det (GeneralLinearGroup.map red (L g)) =
      LinearEquiv.det (originalOrbitComponentAction ρ S hTransport t g) := by
    rw [← det_matrixGroupLinearHom_tensor, ← LinearEquiv.det_conj _ E]
    congr 1
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change (E ((GeneralLinearGroup.map red (L g)).val *ᵥ E.symm x)).val = ρ g x.val
    rw [hE, E.apply_symm_apply]
  rw [hd₀]
  exact hDet g


end NewProof.Local.Orbit
end

/- Source port-4331/sources/OriginalMatrixFrameRecovery.lean  sha256 79864f3d68655e1f7002c3876f72495c59a4b3658736b6c974fc666fbf209d80 -/
noncomputable section
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 450000

namespace NewProof.Local.Orbit

open Matrix LiftingCharZero.TameJordan
open scoped MatrixGroups

universe u

variable {R k G V D J : Type u} [CommRing R] [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
variable [TopologicalSpace G] [TopologicalSpace R] [IsTopologicalRing R]

private theorem basisMatrixAut_mulVec_in_coordinates (b : Module.Basis D k V)
    (g : V ≃ₗ[k] V) (x : D → k) :
    (basisMatrixAut b g).val *ᵥ x = b.equivFun (g (b.equivFun.symm x)) := by
  rw [basisMatrixAut_val]
  have hx : (b.repr (b.equivFun.symm x) : D → k) = x :=
    (b.equivFun_apply _).symm.trans (b.equivFun.apply_symm_apply x)
  calc
    _ = LinearMap.toMatrix b b g.toLinearMap *ᵥ b.repr (b.equivFun.symm x) :=
      congrArg (LinearMap.toMatrix b b g.toLinearMap *ᵥ ·) hx.symm
    _ = b.repr (g (b.equivFun.symm x)) := LinearMap.toMatrix_mulVec_repr b b _ _
    _ = _ := (b.equivFun_apply _).symm

/-- Recover the literal original matrix representation from a checked
equivariant residual frame with an arbitrary finite indexing set. -/
theorem recover_original_matrix_frame
    (f : R →+* k) (hf : Function.Surjective f) (hu : ∀ x, IsUnit (f x) → IsUnit x)
    (θ : kˣ →* Rˣ) (hθ : ∀ x : kˣ, Units.map f.toMonoidHom (θ x) = x)
    (ρ : G →* (V ≃ₗ[k] V)) (b : Module.Basis J k V)
    (L : G →* GL D R) (cL : Continuous L) (E : (D → k) ≃ₗ[k] V)
    (hE : ∀ g x, E ((GeneralLinearGroup.map f (L g)).val *ᵥ x) = ρ g (E x)) :
    ∃ L' : G →* GL J R, Continuous L' ∧
      (GeneralLinearGroup.map f).comp L' = (basisMatrixAut b).comp ρ ∧
      ∀ g, GeneralLinearGroup.det (L' g) = GeneralLinearGroup.det (L g) := by
  let bD := (Pi.basisFun k D).map E
  have hcoord (x : D → k) : bD.equivFun (E x) = x := by
    ext i
    simp [bD]
  have hcoord' (x : D → k) : bD.equivFun.symm x = E x :=
    bD.equivFun.injective ((bD.equivFun.apply_symm_apply x).trans (hcoord x).symm)
  have hB (g : G) : GeneralLinearGroup.map f (L g) = basisMatrixAut bD (ρ g) := by
    apply Units.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    let x : D → k := Pi.single i 1
    change (GeneralLinearGroup.map f (L g)).val *ᵥ x = (basisMatrixAut bD (ρ g)).val *ᵥ x
    rw [basisMatrixAut_mulVec_in_coordinates, hcoord']
    exact (hcoord _).symm.trans (congrArg bD.equivFun (hE g x))
  let e : D ≃ J := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis bD).symm.trans (Module.finrank_eq_card_basis b))
  let B := bD.reindex e
  let L₁ := (reindexMatrixGL e).comp L
  have cR : Continuous (reindexMatrixGL (k := R) e) := by
    apply Continuous.units_map
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  have hL₁ (g : G) : GeneralLinearGroup.map f (L₁ g) = basisMatrixAut B (ρ g) := by
    change GeneralLinearGroup.map f (reindexMatrixGL e (L g)) = basisMatrixAut (bD.reindex e) (ρ g)
    rw [reindexMatrixGL_map, hB, basisMatrixAut_reindex]
  let A := basisMatrixAut (Pi.basisFun k J) (B.equivFun.symm.trans b.equivFun)
  have hA (x : J → k) : A.val *ᵥ x = b.equivFun (B.equivFun.symm x) := by
    simp only [A, basisMatrixAut_mulVec_in_coordinates, Pi.basisFun_equivFun,
      LinearEquiv.refl_apply, LinearEquiv.refl_symm, LinearEquiv.trans_apply]
  have hIntertwine (g : G) : basisMatrixAut b (ρ g) * A = A * GeneralLinearGroup.map f (L₁ g) := by
    rw [hL₁]
    apply Units.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    let x : J → k := Pi.single i 1
    change ((basisMatrixAut b (ρ g)).val * A.val) *ᵥ x =
      (A.val * (basisMatrixAut B (ρ g)).val) *ᵥ x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hA,
      basisMatrixAut_mulVec_in_coordinates, hA, basisMatrixAut_mulVec_in_coordinates,
      b.equivFun.symm_apply_apply, B.equivFun.symm_apply_apply]
  obtain ⟨L',cL',hL',dL'⟩ := lift_in_original_residual_frame f hf hu θ hθ
    ((basisMatrixAut b).comp ρ) L₁ (cR.comp cL) A hIntertwine
  refine ⟨L',cL',hL',fun g => (dL' g).trans ?_⟩
  apply Units.ext
  exact Matrix.det_reindex_self e (L g).val


end NewProof.Local.Orbit
end

/- Source port-4331/sources/AssembleActualOrbitsInOriginalFrame.lean  sha256 adff1c6c5ad5e68f451f6b1fc895dadc4a49a9b7310d17b428e45e38b1127967 -/
noncomputable section
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 520000

namespace NewProof.Local.Orbit

open Matrix LiftingCharZero.TameJordan
open scoped MatrixGroups

universe u

variable {R k G V I J : Type u} [CommRing R] [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [Fintype I] [Fintype J] [DecidableEq J]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable [TopologicalSpace R] [IsTopologicalRing R]
variable (P : Subgroup G) [P.Normal] (ρ : G →* (V ≃ₗ[k] V))
variable (M : I → Submodule (MonoidAlgebra k P)
  (Representation.asModule (constituentAsRepresentation (ρ.comp P.subtype))))

local notation "cl" => fun a : I => @Quotient.mk _ (constituentTypeSetoid M) a

/-- Assemble all actual inertia orbits and restore the given original
residual basis. The formal endpoint is an equality of representations
in the original general linear group with its original index. -/
theorem assemble_actual_orbits_in_original_frame
    (hS : ∀ a : I, IsSimpleModule (MonoidAlgebra k P) (M a))
    (hi : iSupIndep M) (ht : iSup M = ⊤) (b : Module.Basis J k V)
    (red : R →+* k) (hs : Function.Surjective red)
    (hu : ∀ x, IsUnit (red x) → IsUnit x) (θ : kˣ →* Rˣ)
    (hθ : ∀ x : kˣ, Units.map red.toMonoidHom (θ x) = x) :
    letI := actualConstituentTypeAction P ρ M hS hi ht
    let S := originalConstituentTypeSubmodule P ρ M
    (∀ a : I, Nonempty (OriginalOrbitIntegralLift ρ (originalOrbitComponent (G := G) S (cl a)) red θ)) →
    ∃ (L : G →* GL J R) (ε : G →* Rˣ), Continuous L ∧
      (GeneralLinearGroup.map red).comp L = (basisMatrixAut b).comp ρ ∧
      (∀ g, ε g ^ 2 = 1) ∧
      ∀ g, GeneralLinearGroup.det (L g) = ε g * θ (GeneralLinearGroup.det (basisMatrixAut b (ρ g))) := by
  intro S hL
  obtain ⟨D,fD,eD,L,E,ε,cL,hE,hε,dL⟩ :=
    assemble_actual_orbit_representatives P ρ M hS hi ht red θ hL
  let : Fintype D := fD
  let : DecidableEq D := eD
  obtain ⟨L',cL',hL',dL'⟩ := recover_original_matrix_frame red hs hu θ hθ ρ b L cL E hE
  refine ⟨L',ε,cL',hL',hε,fun g => (dL' g).trans ?_⟩
  rw [basisMatrixAut_det, dL]


end NewProof.Local.Orbit
end
