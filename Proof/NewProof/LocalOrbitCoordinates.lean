module

public import NewProof.LocalOrbitTypes
public import IntegralCosetMatrixInduction
public import TensorStabilizerBlock
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import ActualInertiaMaschkeDecomposition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.GroupTheory.Index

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
 - MainNumberFiveSecondTameBlocks433.lean sha256 85c5a5481f0f2c6c8a56632a3698fe1ff3c5f88e70aee77325ea9eb0ed17823b
-/
open LiftingCharZero LiftingCharZero.CHT LiftingCharZero.TameJordan TameJordanCentralizerDet

/- MainNumberFiveSecondTameBlocks433.lean, lines 1327–1354 -/
/- Source port-4331/sources/OriginalMultiplicityLift.lean  sha256 9d658bb6946ce8ccb18cba8c32036fd5afb21b40b5810b50af9c2db125691ccd -/
noncomputable section
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 850000

namespace NewProof.Local.Orbit

open Matrix
open scoped MatrixGroups

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The genuine coordinate change from linear representations on the
original residue space to matrices in its chosen basis. -/
def basisMatrixAut {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I k V) :
    (V ≃ₗ[k] V) →* GL I k :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).symm.toMonoidHom

@[simp] theorem basisMatrixAut_val {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I k V)
    (g : V ≃ₗ[k] V) : (basisMatrixAut b g).val = LinearMap.toMatrix b b g.toLinearMap := rfl

theorem basisMatrixAut_det {I : Type*} [Fintype I] [DecidableEq I] (b : Module.Basis I k V)
    (g : V ≃ₗ[k] V) : GeneralLinearGroup.det (basisMatrixAut b g) = LinearEquiv.det g := by
  apply Units.ext
  change (basisMatrixAut b g).val.det = (LinearEquiv.det g).val
  rw [basisMatrixAut_val, LinearMap.det_toMatrix, LinearEquiv.coe_det]


end NewProof.Local.Orbit
end

/- MainNumberFiveSecondTameBlocks433.lean, lines 1418–1600 -/
/- Source port-4331/sources/ResidualTensorBasisComparison.lean  sha256 14dfa9d1138f743c6fbb4b07a58906a7178e3ae9282e7d9bb7a647f549769797 -/
noncomputable section
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 350000

namespace NewProof.Local.Orbit

open Matrix LiftingCharZero.TameJordan
open scoped TensorProduct MatrixGroups Kronecker

variable {k G W M V I J : Type*} [Field k] [Group G]
variable [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M]
variable [AddCommGroup V] [Module k V]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The coordinates of the two original actions in their chosen bases,
and the two coordinate matrices produced by the tame lift, use the
same tensor product frame. -/
theorem residualTensorBasis_equivariant
    (b : Module.Basis I k W) (d : Module.Basis J k M)
    (A : G →* (W ≃ₗ[k] W)) (B : G →* (M ≃ₗ[k] M)) (r : G →* (V ≃ₗ[k] V))
    (E : W ⊗[k] M ≃ₗ[k] V)
    (hE : ∀ g, E.toLinearMap.comp (TensorProduct.map (A g).toLinearMap (B g).toLinearMap) =
      (r g).toLinearMap.comp E.toLinearMap) :
    let e := (b.tensorProduct d).equivFun.symm.trans E
    ∀ g x, e (matrixGroupLinearHom (tensorStabilizerBlock
      ((basisMatrixAut b).comp A) ((basisMatrixAut d).comp B) g) x) = r g (e x) := by
  intro e g x
  let β := b.tensorProduct d
  let F := TensorProduct.map (A g).toLinearMap (B g).toLinearMap
  have hM : (tensorStabilizerBlock ((basisMatrixAut b).comp A)
      ((basisMatrixAut d).comp B) g).val = LinearMap.toMatrix β β F := by
    change (basisMatrixAut b (A g)).val ⊗ₖ (basisMatrixAut d (B g)).val = _
    rw [basisMatrixAut_val, basisMatrixAut_val]
    ext ⟨i,j⟩ ⟨i',j'⟩
    simp only [Matrix.kronecker_apply, LinearMap.toMatrix_apply, β, F, Module.Basis.tensorProduct_apply,
      TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply, LinearEquiv.coe_coe, smul_eq_mul]
    exact mul_comm _ _
  change E (β.equivFun.symm (Matrix.toLin' ((tensorStabilizerBlock
    ((basisMatrixAut b).comp A) ((basisMatrixAut d).comp B) g).val) x)) =
      r g (E (β.equivFun.symm x))
  rw [hM]
  have hx : (β.repr (β.equivFun.symm x) : I × J → k) = x := β.equivFun.apply_symm_apply x
  have hxF : Matrix.toLin' (LinearMap.toMatrix β β F) x =
      β.equivFun (F (β.equivFun.symm x)) := by
    have hm := LinearMap.toMatrix_mulVec_repr β β F (β.equivFun.symm x)
    rw [hx] at hm
    exact hm
  rw [hxF, LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (hE g) (β.equivFun.symm x)


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ResidualBasisAutomorphism.lean  sha256 9a086c9c44471c031bb86d69a48e520b1832b55e4645a79bdd65309c394e246e -/
noncomputable section
set_option maxHeartbeats 5000000

namespace NewProof.Local.Orbit

open Matrix LiftingCharZero.TameJordan
open scoped MatrixGroups

variable {k W I : Type*} [Field k] [AddCommGroup W] [Module k W]
variable [Fintype I] [DecidableEq I]

/-- Recover the actual linear action on the original constituent space
from the matrices in the fixed constituent basis. -/
def basisLinearAut (b : Module.Basis I k W) : GL I k →* (W ≃ₗ[k] W) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k W).toMonoidHom.comp
    (Units.map (LinearMap.toMatrixAlgEquiv b).symm.toMonoidHom)

theorem basisMatrixAut_basisLinearAut (b : Module.Basis I k W) (g : GL I k) :
    basisMatrixAut b (basisLinearAut b g) = g := by
  apply Units.ext
  change LinearMap.toMatrixAlgEquiv b ((LinearMap.toMatrixAlgEquiv b).symm g.val) = g.val
  exact (LinearMap.toMatrixAlgEquiv b).apply_symm_apply g.val

theorem basisLinearAut_basisMatrixAut (b : Module.Basis I k W) (g : W ≃ₗ[k] W) :
    basisLinearAut b (basisMatrixAut b g) = g := by
  apply LinearEquiv.ext
  intro x
  change (LinearMap.toMatrixAlgEquiv b).symm (LinearMap.toMatrixAlgEquiv b g.toLinearMap) x = g x
  exact congrArg (fun f : Module.End k W => f x)
    ((LinearMap.toMatrixAlgEquiv b).symm_apply_apply g.toLinearMap)


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ActualInertiaSimpleCoordinates.lean  sha256 2b8f6d1fe501407b29666fc4d539dd5f78c93909a33809064527b7e893beda26 -/
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 420000

namespace NewProof.Local.Orbit

open Matrix LiftingCharZero.TameJordan
open scoped MatrixGroups

variable {k G V W : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- An actual linear intertwining equivalence is an equivalence of the
corresponding original group-algebra modules. -/
def groupAlgebraEquivOfIntertwiner (α : G →* (V ≃ₗ[k] V)) (β : G →* (W ≃ₗ[k] W))
    (e : V ≃ₗ[k] W) (he : ∀ g x, e (α g x) = β g (e x)) :
    (constituentAsRepresentation α).asModule ≃ₗ[MonoidAlgebra k G]
      (constituentAsRepresentation β).asModule :=
  let e₁ := (constituentAsRepresentation α).asModuleEquiv
  let e₂ := (constituentAsRepresentation β).asModuleEquiv
  let F := constituentGroupAlgebraHom α β ⟨e.toLinearMap, he⟩
  LinearEquiv.ofBijective F
    (e₂.symm.bijective.comp (e.bijective.comp e₁.bijective))

variable (P : Subgroup G) (ρ : G →* (V ≃ₗ[k] V))

local notation "A" => MonoidAlgebra k P
local notation "rP" => constituentAsRepresentation (ρ.comp P.subtype)
local notation "X" => Representation.asModule rP
local notation "eX" => Representation.asModuleEquiv rP

/-- Returning an original inertia submodule to the original vector
coordinates keeps its group-algebra module structure up to the
canonical linear equivalence. -/
def actualInertiaSubmoduleGroupAlgebraEquiv (S : Submodule A X) :
    (constituentAsRepresentation (actualInertiaSubmoduleAction P ρ S)).asModule ≃ₗ[A] S := by
  let U := actualInertiaSubmodule P ρ S
  let τ := actualInertiaSubmoduleAction P ρ S
  let eU := (constituentAsRepresentation τ).asModuleEquiv
  let F := constituentGroupAlgebraHom τ (ρ.comp P.subtype) ⟨U.subtype, fun _ _ => rfl⟩
  have hF : Function.Injective F := by
    intro x y h
    apply eU.injective
    apply U.subtype_injective
    apply (eX).symm.injective
    exact h
  have hR : LinearMap.range F = S := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (actualInertiaSubmodule_mem P ρ S (eU y).val).mp (eU y).property
    · intro hx
      have h : eX x ∈ U := (actualInertiaSubmodule_mem P ρ S (eX x)).mpr (by simpa using hx)
      refine ⟨eU.symm ⟨eX x,h⟩, ?_⟩
      change (eX).symm (eU (eU.symm ⟨eX x,h⟩)).val = x
      rw [eU.apply_symm_apply, LinearEquiv.symm_apply_apply]
  exact (LinearEquiv.ofInjective F hF).trans (LinearEquiv.ofEq _ _ hR)

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem basisMatrixAut_equivariant (b : Module.Basis I k V) (h : V ≃ₗ[k] V) (x : V) :
    matrixGroupLinearHom (basisMatrixAut b h) (b.equivFun x) = b.equivFun (h x) := by
  change Matrix.toLin' (LinearMap.toMatrix b b h.toLinearMap) (b.equivFun x) = _
  change LinearMap.toMatrix'.symm (LinearMap.toMatrix'
    (LinearEquiv.arrowCongr b.equivFun b.equivFun h.toLinearMap)) (b.equivFun x) = _
  rw [LinearEquiv.symm_apply_apply]
  change b.equivFun (h (b.equivFun.symm (b.equivFun x))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- A simple original inertia submodule is still simple in its actual
residual matrix coordinates. -/
theorem actual_inertia_simple_in_basis (S : Submodule A X) [IsSimpleModule A S]
    (b : Module.Basis I k (actualInertiaSubmodule P ρ S)) :
    IsSimpleModule A (constituentAsRepresentation
      (matrixGroupLinearHom.comp ((basisMatrixAut b).comp (actualInertiaSubmoduleAction P ρ S)))).asModule := by
  let τ := actualInertiaSubmoduleAction P ρ S
  let τ' := matrixGroupLinearHom.comp ((basisMatrixAut b).comp τ)
  let e := groupAlgebraEquivOfIntertwiner τ τ' b.equivFun
    (fun g x => (basisMatrixAut_equivariant b (τ g) x).symm)
  exact IsSimpleModule.congr (e.symm.trans (actualInertiaSubmoduleGroupAlgebraEquiv P ρ S))


end NewProof.Local.Orbit
end


/- MainNumberFiveSecondTameBlocks433.lean, lines 1792–1847 -/
/- Source port-4331/sources/ResidualMatrixBasisReindex.lean  sha256 ce75a55861c8af81f1ed0674544edcce211361f6920a335cad97c286d1459113 -/
noncomputable section
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 400000

namespace NewProof.Local.Orbit

open Matrix LiftingCharZero.TameJordan
open scoped MatrixGroups

section Matrix

variable {k K I J : Type*} [CommRing k] [CommRing K]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Reindex both matrix coordinates along an actual equivalence,
retaining the inverse matrix and the group law. -/
def reindexMatrixGL (e : I ≃ J) : GL I k →* GL J k :=
  Units.map (Matrix.reindexAlgEquiv k k e).toMonoidHom

theorem reindexMatrixGL_map (f : k →+* K) (e : I ≃ J) (A : GL I k) :
    GeneralLinearGroup.map f (reindexMatrixGL e A) =
      reindexMatrixGL e (GeneralLinearGroup.map f A) := by
  apply Units.ext
  rfl

end Matrix

variable {k V I J : Type*} [Field k] [AddCommGroup V] [Module k V]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Reindexing the chosen basis agrees with reindexing the actual
matrix of the original automorphism. -/
theorem basisMatrixAut_reindex (b : Module.Basis I k V) (e : I ≃ J) (h : V ≃ₗ[k] V) :
    basisMatrixAut (b.reindex e) h = reindexMatrixGL (k := k) e (basisMatrixAut b h) := by
  apply Units.ext
  ext i j
  change LinearMap.toMatrix (b.reindex e) (b.reindex e) h.toLinearMap i j =
    LinearMap.toMatrix b b h.toLinearMap (e.symm i) (e.symm j)
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]

theorem basisMatrixAut_standard (A : GL I k) :
    basisMatrixAut (Pi.basisFun k I) (matrixGroupLinearHom A) = A := by
  apply Units.ext
  rw [basisMatrixAut_val, LinearMap.toMatrix_eq_toMatrix']
  change LinearMap.toMatrix' (Matrix.toLin' A.val) = A.val
  exact LinearMap.toMatrix'_toLin' A.val


end NewProof.Local.Orbit
end


/- MainNumberFiveSecondTameFrames433.lean, lines 25–285 -/
/- Source port-4331/sources/IsotypicTypeStabilizerComparison.lean  sha256 0f0604d9f66f56470a60b76447d8684b8a63267ed1ccee1190068ffe5de62ee3 -/
noncomputable section
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 430000

namespace NewProof.Local.Orbit

variable {k G W V J : Type*} [Field k] [Group G]
variable [AddCommGroup W] [Module k W] [Nontrivial W] [Module.Finite k W]
variable [AddCommGroup V] [Module k V]
variable (P : Subgroup G) [P.Normal]
variable (ρ : G →* (V ≃ₗ[k] V)) (τ : P →* (W ≃ₗ[k] W))

local notation "U" => residualConstituentSpan ρ P τ

/-- A constituent type is fixed by the original group exactly when its
actual isotypic subspace is fixed by the original action. The nonzero
coordinate of a conjugated simple embedding supplies the intertwiner. -/
theorem residualIsotypic_stabilizer_eq_typeStabilizer
    [IsSimpleModule (MonoidAlgebra k P) (Representation.asModule (constituentAsRepresentation τ))]
    (ι : W →ₗ[k] U) (hι : Function.Injective ι)
    (hιτ : ∀ a x, (ι (τ a x)).val = ρ a.val (ι x).val)
    (B : P →* (U ≃ₗ[k] U)) (hB : ∀ a x, (B a x).val = ρ a.val x.val)
    (E : U ≃ₗ[k] (J → W)) (hE : ∀ a x j, E (B a x) j = τ a (E x j)) :
    residualSubmoduleStabilizer ρ U = residualConstituentTypeStabilizer P τ := by
  ext g
  constructor
  · intro hg
    change ∀ x : V, x ∈ U ↔ ρ g x ∈ U at hg
    let i : W →ₗ[k] U := ((ρ g).toLinearMap.comp ((U).subtype.comp ι)).codRestrict U
      (fun x => (hg (ι x).val).mp (ι x).property)
    have hi : Function.Injective i := fun w w' h =>
      hι (Subtype.ext ((ρ g).injective (congrArg Subtype.val h)))
    let F (j : J) : W →ₗ[k] W := (LinearMap.proj j).comp (E.toLinearMap.comp i)
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    have hn : ∃ j, F j ≠ 0 := by
      by_contra! hz
      apply hw
      apply hi
      apply E.injective
      funext j
      exact (DFunLike.congr_fun (hz j) w).trans ((DFunLike.congr_fun (hz j) 0).symm)
    obtain ⟨j, hj⟩ := hn
    let act := (MulAut.conjNormal g : MulAut P)
    have hiτ (a : P) (x : W) : i (τ a x) = B (act a) (i x) := by
      apply Subtype.ext
      rw [hB]
      change ρ g (ι (τ a x)).val = ρ (act a).val (ρ g (ι x).val)
      rw [hιτ]
      change (ρ g * ρ a.val) (ι x).val = (ρ (act a).val * ρ g) (ι x).val
      rw [← map_mul, ← map_mul]
      have he : g * a.val = (act a).val * g := by
        simp only [act, MulAut.conjNormal_apply]
        group
      rw [he]
    let τg := τ.comp act.toMonoidHom
    let f : constituentMultiplicity τ τg := ⟨F j, fun a x => by
      change E (i (τ a x)) j = τ (act a) (E (i x) j)
      rw [hiτ, hE]⟩
    let L := constituentGroupAlgebraHom τ τg f
    have hL : L ≠ 0 := by
      intro h
      apply hj
      ext x
      let f₁ := Representation.asModuleEquiv (constituentAsRepresentation τ)
      let f₂ := Representation.asModuleEquiv (constituentAsRepresentation τg)
      have hh := congrArg f₂ (DFunLike.congr_fun h (f₁.symm x))
      change f₂ (f₂.symm (F j (f₁ (f₁.symm x)))) = f₂ 0 at hh
      simpa only [LinearEquiv.apply_symm_apply, map_zero, LinearMap.zero_apply] using hh
    have hF : Function.Injective (F j) := by
      intro x y h
      let f₁ := Representation.asModuleEquiv (constituentAsRepresentation τ)
      apply f₁.symm.injective
      apply LinearMap.injective_of_ne_zero hL
      change (Representation.asModuleEquiv (constituentAsRepresentation τg)).symm
          (F j (f₁ (f₁.symm x))) =
        (Representation.asModuleEquiv (constituentAsRepresentation τg)).symm
          (F j (f₁ (f₁.symm y)))
      rw [f₁.apply_symm_apply, f₁.apply_symm_apply, h]
    let X := LinearEquiv.ofBijective (F j) ⟨hF, LinearMap.injective_iff_surjective.mp hF⟩
    refine ⟨X, fun a => mul_inv_eq_iff_eq_mul.mpr ?_⟩
    ext x
    exact f.property a x
  · rintro ⟨X, hX⟩
    have hInt (a : P) (x : W) :
        X (originalConjugateConstituent P g τ a x) = τ a (X x) := by
      let b := MulAut.conjNormal g⁻¹ a
      have hb : MulAut.conjNormal g b = a := by
        change MulAut.conjNormal g (MulAut.conjNormal g⁻¹ a) = a
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      change X (τ b x) = τ a (X x)
      rw [← hb]
      exact DFunLike.congr_fun (mul_inv_eq_iff_eq_mul.mp (hX b)) x
    have hm : (U).map (ρ g).toLinearMap = U :=
      (constituentSpan_map_transport ρ P τ g).trans
        (constituentSpan_eq_of_intertwiner ρ P (originalConjugateConstituent P g τ) τ X hInt)
    intro x
    calc
      x ∈ U ↔ ρ g x ∈ (U).map (ρ g).toLinearMap := by
        rw [Submodule.mem_map_equiv (e := ρ g), LinearEquiv.symm_apply_apply]
      _ ↔ ρ g x ∈ U := by rw [hm]


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ActualConstituentTypeStabilizerComparison.lean  sha256 9582bd28952b8e25c708db313e4a1023a4268162540b774945725ced3d2d2066 -/
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 500000

namespace NewProof.Local.Orbit

variable {k G V I : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable [Module.Finite k V] [Fintype I]
variable (P : Subgroup G) [P.Normal] (ρ : G →* (V ≃ₗ[k] V))
variable (M : I → Submodule (MonoidAlgebra k P)
  (Representation.asModule (constituentAsRepresentation (ρ.comp P.subtype))))

local notation "A" => MonoidAlgebra k P
local notation "rP" => constituentAsRepresentation (ρ.comp P.subtype)
local notation "X" => Representation.asModule rP
local notation "eX" => Representation.asModuleEquiv rP
local notation "cl" => fun a : I => @Quotient.mk _ (constituentTypeSetoid M) a

/-- The actual permutation stabilizer of a type class is the original
constituent stabilizer defined by conjugation intertwiners. This is the
same subgroup used for the normalized local constituent extension. -/
theorem actualConstituentTypeAction_stabilizer_eq_intertwiner
    (hS : ∀ a : I, IsSimpleModule A (M a)) (hi : iSupIndep M) (hT : iSup M = ⊤) (a : I) :
    letI := actualConstituentTypeAction P ρ M hS hi hT
    MulAction.stabilizer G (cl a) =
      residualConstituentTypeStabilizer P (actualInertiaSubmoduleAction P ρ (M a)) := by
  let _ := actualConstituentTypeAction P ρ M hS hi hT
  rw [actualConstituentTypeAction_stabilizer P ρ M hS hi hT (cl a)]
  let W := actualInertiaSubmodule P ρ (M a)
  let τ := actualInertiaSubmoduleAction P ρ (M a)
  let S := constituentTypeSummand M (cl a)
  let U := actualInertiaSubmodule P ρ S
  let rτ := constituentAsRepresentation τ
  let eW := Representation.asModuleEquiv rτ
  let i : constituentMultiplicity τ (ρ.comp P.subtype) := ⟨W.subtype, fun _ _ => rfl⟩
  let F := constituentGroupAlgebraHom τ (ρ.comp P.subtype) i
  have hF : Function.Injective F := by
    intro x y h
    apply eW.injective
    apply W.subtype_injective
    apply (eX).symm.injective
    exact h
  have hRan : LinearMap.range F = M a := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      apply (actualInertiaSubmodule_mem P ρ (M a) (eW y).val).mp
      exact (eW y).property
    · intro hx
      have h : eX x ∈ W := (actualInertiaSubmodule_mem P ρ (M a) (eX x)).mpr (by simpa using hx)
      refine ⟨eW.symm ⟨eX x, h⟩, ?_⟩
      change (eX).symm (eW (eW.symm ⟨eX x,h⟩)).val = x
      rw [eW.apply_symm_apply, LinearEquiv.symm_apply_apply]
  let f := (LinearEquiv.ofInjective F hF).trans (LinearEquiv.ofEq _ _ hRan)
  let : IsSimpleModule A (M a) := hS a
  let : IsSimpleModule A (Representation.asModule rτ) := IsSimpleModule.congr f
  let : Nontrivial (Representation.asModule rτ) := IsSimpleModule.nontrivial A _
  let : Nontrivial W := eW.injective.nontrivial
  have hU : residualConstituentSpan ρ P τ = U := by
    unfold residualConstituentSpan
    rw [constituentHomSpan_groupAlgebra_eq]
    change actualInertiaSubmodule P ρ (simpleTypeHomSpan A X (Representation.asModule rτ)) = U
    rw [simpleTypeHomSpan_eq_of_source_equiv f, ← (constituentTypeSummands_internal M hS hi hT).1 a]
  have hle : W ≤ U := by
    apply Submodule.map_mono
    exact (show M a ≤ S from le_iSup₂
      (f := fun l (_ : cl l = cl a) => M l) a rfl)
  let iU := Submodule.inclusion hle
  let B := actualInertiaSubmoduleAction P ρ S
  have hIncl (a' : P) (x : W) : (iU (τ a' x)).val = ρ a'.val (iU x).val := rfl
  obtain ⟨E, hE⟩ := actualConstituentIsotypicFrame P ρ M hi a
  let J := {j : I // cl j = cl a}
  have h := residualIsotypic_stabilizer_eq_typeStabilizer (J := J) P ρ τ
  rw [hU] at h
  exact h iU (Submodule.inclusion_injective hle) hIncl B (fun _ _ => rfl) E hE


end NewProof.Local.Orbit
end

/- Source port-4331/sources/OriginalConstituentFiniteImageQuotient.lean  sha256 f41624afa5d9e4a424bdc2f96630c86376c58f88495c48be5f8d218c409c7c0a -/
noncomputable section
set_option maxHeartbeats 7300000
set_option synthInstance.maxHeartbeats 430000

namespace NewProof.Local.Orbit

variable {k P W V : Type*} [Field k] [Group P]
variable [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]
variable (τ : P →* (W ≃ₗ[k] W)) (ρ : P →* (V ≃ₗ[k] V))

/-- Restriction to an embedded constituent is a surjection from the
original residual image to the actual constituent image. -/
theorem originalConstituentFiniteImage_quotient
    (ι : W →ₗ[k] V) (hι : Function.Injective ι)
    (hτ : ∀ a x, ι (τ a x) = ρ a (ι x)) :
    ∃ f : ρ.range →* τ.range, Function.Surjective f ∧
      f.comp ρ.rangeRestrict = τ.rangeRestrict := by
  let q := ρ.rangeRestrict
  let t := τ.rangeRestrict
  have hker : q.ker ≤ t.ker := by
    intro a ha
    change t a = 1
    apply Subtype.ext
    change τ a = 1
    have hh : ρ a = 1 := congrArg Subtype.val (show q a = 1 from ha)
    apply LinearEquiv.ext
    intro x
    apply hι
    rw [hτ, hh]
    rfl
  let f := q.liftOfSurjective ρ.rangeRestrict_surjective ⟨t, hker⟩
  have he : f.comp q = t := MonoidHom.liftOfRightInverse_comp _ _ _ _
  refine ⟨f, ?_, he⟩
  intro y
  obtain ⟨a, rfl⟩ := τ.rangeRestrict_surjective y
  exact ⟨q a, DFunLike.congr_fun he a⟩

theorem originalConstituentFiniteImage_card_dvd
    (ι : W →ₗ[k] V) (hι : Function.Injective ι)
    (hτ : ∀ a x, ι (τ a x) = ρ a (ι x)) :
    Nat.card τ.range ∣ Nat.card ρ.range := by
  obtain ⟨f,hf,_⟩ := originalConstituentFiniteImage_quotient τ ρ ι hι hτ
  have h := Subgroup.card_range_dvd f
  rw [MonoidHom.range_eq_top_of_surjective f hf, Nat.card_congr Subgroup.topEquiv.toEquiv] at h
  exact h

variable {G : Type*} [Group G] (N : Subgroup G) (ρG : G →* (V ≃ₗ[k] V))
variable (S : Submodule (MonoidAlgebra k N)
  (Representation.asModule (constituentAsRepresentation (ρG.comp N.subtype))))

/-- The actual finite image of a selected original inertia submodule
inherits prime-to-coefficient order directly from the actual original
residual inertia image. -/
theorem actual_inertia_constituent_image_card_prime_to (p : ℕ)
    (hp : ¬ p ∣ Nat.card (ρG.comp N.subtype).range) :
    ¬ p ∣ Nat.card (actualInertiaSubmoduleAction N ρG S).range := by
  let U := actualInertiaSubmodule N ρG S
  intro hd
  apply hp
  exact hd.trans (originalConstituentFiniteImage_card_dvd
    (actualInertiaSubmoduleAction N ρG S) (ρG.comp N.subtype)
      U.subtype U.subtype_injective (fun _ _ => rfl))


end NewProof.Local.Orbit
end
