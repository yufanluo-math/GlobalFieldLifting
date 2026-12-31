module

public import NewProof.LocalOrbitRecords
public import FiniteDimensionalInertiaMaschke
public import FiniteResidualBlockDescent
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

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

/- MainNumberFiveSecondTameBlocks433.lean, lines 1601–1791 -/
/- Source normalized-inertia-bridge-4331/DirectSumResidualMatrixConjugation.lean  sha256 2b73561a1b9839a0cc362a8bce1cbedd58a0b088c574ca60b1d7cf3fdf35b60f -/
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 500000

namespace NewProof.Local.Orbit

open Matrix LiftingCharZero.TameJordan
open scoped BigOperators DirectSum MatrixGroups

variable {k G V J : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable [Fintype J] [DecidableEq J]
variable (D : J → Type*) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

/-- A direct sum of actual invariant residual subspaces gives a
literal matrix conjugation between the original ambient action and
the original block actions in the chosen factor bases. -/
theorem direct_sum_residual_matrix_conjugation
    (U : J → Submodule k V) (hD : iSupIndep U) (hTop : (⨆ j, U j) = ⊤)
    (ρ : G →* (V ≃ₗ[k] V)) (A : ∀ j, G →* (U j ≃ₗ[k] U j))
    (hA : ∀ j g x, (A j g x).val = ρ g x.val)
    (b : ∀ j, Module.Basis (D j) k (U j)) (β : Module.Basis (Σ j, D j) k V) :
    ∃ C : GL (Σ j, D j) k, ∀ g,
      basisMatrixAut β (ρ g) * C =
        C * dependentBlockDiagonalGL D (fun j => basisMatrixAut (b j) (A j g)) := by
  let t : ((Σ j, D j) → k) ≃ₗ[k] (∀ j, D j → k) :=
    { toFun := fun x j i => x ⟨j,i⟩
      invFun := fun y a => y a.fst a.snd
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let a := DirectSum.linearEquivFunOnFintype k J (fun j => ↥(U j))
  let u := LinearEquiv.ofBijective (DirectSum.coeLinearMap U)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hD hTop)
  let e := t.trans ((LinearEquiv.piCongrRight (fun j => (b j).equivFun.symm)).trans (a.symm.trans u))
  have hsum (x : (Σ j, D j) → k) :
      e x = ∑ j, ((b j).equivFun.symm (fun i => x ⟨j,i⟩)).val := by
    let y := fun j => (b j).equivFun.symm (fun i => x ⟨j,i⟩)
    change u (a.symm y) = ∑ j, (y j).val
    have hy (j : J) : (a.symm y) j = y j := congrFun (a.apply_symm_apply y) j
    calc
      _ = u (∑ j, DirectSum.of (fun j => ↥(U j)) j (a.symm y j)) := by
        rw [DirectSum.sum_univ_of]
      _ = ∑ j, (y j).val := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hy]
        change DirectSum.coeLinearMap U (DirectSum.of (fun j => ↥(U j)) j (y j)) = (y j).val
        rw [DirectSum.coeLinearMap_of]
  let B (g : G) := dependentBlockDiagonalGL D (fun j => basisMatrixAut (b j) (A j g))
  have he (g : G) (x : (Σ j, D j) → k) :
      e (matrixGroupLinearHom (B g) x) = ρ g (e x) := by
    rw [hsum, hsum, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hA]
    let y := fun i => x ⟨j,i⟩
    have h (i : D j) : (matrixGroupLinearHom (B g) x) ⟨j,i⟩ =
        (b j).equivFun (A j g ((b j).equivFun.symm y)) i := by
      have hh := basisMatrixAut_equivariant (b j) (A j g) ((b j).equivFun.symm y)
      rw [(b j).equivFun.apply_symm_apply] at hh
      exact (dependentBlockDiagonalGL_mulVec D (fun j => basisMatrixAut (b j) (A j g)) x j i).trans
        (congrFun hh i)
    rw [show (fun i => (matrixGroupLinearHom (B g) x) ⟨j,i⟩) =
      (b j).equivFun (A j g ((b j).equivFun.symm y)) from funext h,
      (b j).equivFun.symm_apply_apply]
  let Cₑ := β.equivFun.trans e
  refine ⟨basisMatrixAut β Cₑ, fun g => ?_⟩
  change basisMatrixAut β (ρ g) * basisMatrixAut β Cₑ = basisMatrixAut β Cₑ * B g
  rw [← basisMatrixAut_basisLinearAut β (B g), ← map_mul, ← map_mul]
  apply congrArg (basisMatrixAut β)
  apply LinearEquiv.ext
  intro x
  change ρ g (e (β.equivFun x)) = e (β.equivFun (basisLinearAut β (B g) x))
  have h := basisMatrixAut_equivariant β (basisLinearAut β (B g)) x
  rw [basisMatrixAut_basisLinearAut] at h
  rw [← h, he]


end NewProof.Local.Orbit
end

/- Source normalized-inertia-bridge-4331/InertiaMatrixBlocksInBasis.lean  sha256 1992b0c45c249a0465182a29e22046f46275119ebaf7d8af00830f8e3894630e -/
noncomputable section
set_option maxHeartbeats 13500000
set_option synthInstance.maxHeartbeats 540000

namespace NewProof.Local.Orbit

open Matrix LiftingCharZero.TameJordan
open scoped MatrixGroups DirectSum

universe u

variable {k K Γ I : Type u} [Field k] [Field K] [Algebra k K]
variable [Group Γ] [Finite Γ] [Fintype I] [DecidableEq I]
variable (p : ℕ) [CharP K p]

/-- A finite prime-to-coefficient group action admits a simple
matrix block decomposition over the chosen coefficient extension.
The starting matrix representation agrees by an explicit reindexing
and conjugation with the matrices of those actual simple blocks. -/
theorem inertia_matrix_blocks_in_reindexed_basis
    (ρ : Γ →* GL I k) (hord : ¬ p ∣ Nat.card Γ) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (q : I ≃ (Σ j, Fin (d j)))
      (C : GL (Σ j, Fin (d j)) K) (τ : ∀ j, Γ →* GL (Fin (d j)) K),
      (∀ j, IsSimpleModule (MonoidAlgebra K Γ)
        (constituentAsRepresentation ((matrixGroupLinearHom (R := K)).comp (τ j))).asModule) ∧
      (∀ j, Nonempty (Fin (d j))) ∧
      ∀ g, basisMatrixAut ((Pi.basisFun K I).reindex q)
          (matrixGroupLinearHom (GeneralLinearGroup.map (algebraMap k K) (ρ g))) * C =
        C * dependentBlockDiagonalGL (fun j => Fin (d j)) (fun j => τ j g) := by
  classical
  let R : Γ →* ((I → K) ≃ₗ[K] (I → K)) :=
    matrixGroupLinearHom.comp ((GeneralLinearGroup.map (algebraMap k K)).comp ρ)
  let P := (⊤ : Subgroup Γ)
  let x := Subgroup.topEquiv (G := Γ)
  have hordP : ¬ p ∣ Nat.card (R.comp P.subtype).range := fun h =>
    hord (h.trans ((Subgroup.card_range_dvd (R.comp P.subtype)).trans
      (dvd_of_eq (Nat.card_congr x.toEquiv))))
  let : Finite P := Finite.of_injective Subtype.val Subtype.val_injective
  let : Finite (R.comp P.subtype).range :=
    Finite.of_surjective (R.comp P.subtype).rangeRestrict (R.comp P.subtype).rangeRestrict_surjective
  obtain ⟨s,hS,hD,hT⟩ := finite_dimensional_inertia_maschke R P p hordP
  let n := Fintype.card ↥s
  let q₀ := (Fintype.equivFin ↥s).symm
  let M (j : Fin n) := (q₀ j).val
  have hM (j : Fin n) : IsSimpleModule (MonoidAlgebra K P) (M j) := hS (q₀ j)
  have hD₀ : iSupIndep M := hD.comp q₀.injective
  have hT₀ : iSup M = ⊤ := (q₀.iSup_comp (g := fun a : ↥s => a.val)).trans hT
  let U := fun j => actualInertiaSubmodule P R (M j)
  obtain ⟨hDU, hTU⟩ := actualInertiaSubmodule_direct P R M hD₀ hT₀
  let d (j : Fin n) := Module.finrank K (U j)
  let b (j : Fin n) : Module.Basis (Fin (d j)) K (U j) := Module.finBasis K (U j)
  let D := fun j => Fin (d j)
  let v := LinearEquiv.piCurry K (fun (j : Fin n) (_ : D j) => K)
  let a := DirectSum.linearEquivFunOnFintype K (Fin n) (fun j => ↥(U j))
  let u := LinearEquiv.ofBijective (DirectSum.coeLinearMap U)
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hDU hTU)
  let e := v.trans ((LinearEquiv.piCongrRight (fun j => (b j).equivFun.symm)).trans (a.symm.trans u))
  have hd : Fintype.card (Σ j, D j) = Fintype.card I := by
    have h := e.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
    exact h
  let q := Fintype.equivOfCardEq hd.symm
  let β := (Pi.basisFun K I).reindex q
  let A (j : Fin n) := (actualInertiaSubmoduleAction P R (M j)).comp x.symm.toMonoidHom
  let τ (j : Fin n) := (basisMatrixAut (b j)).comp (A j)
  have hA (j : Fin n) (g : Γ) (y : U j) : (A j g y).val = R g y.val := rfl
  obtain ⟨C,hC⟩ := direct_sum_residual_matrix_conjugation D U hDU hTU R A hA b β
  refine ⟨n,d,q,C,τ,?_,?_,?_⟩
  · intro j
    let : IsSimpleModule (MonoidAlgebra K P) (M j) := hM j
    have h := actual_inertia_simple_in_basis P R (M j) (b j)
    let T := constituentAsRepresentation (matrixGroupLinearHom.comp (τ j))
    have hT : T.comp x.toMonoidHom =
        constituentAsRepresentation (matrixGroupLinearHom.comp
          ((basisMatrixAut (b j)).comp (actualInertiaSubmoduleAction P R (M j)))) := by
      apply MonoidHom.ext
      intro g
      change (matrixGroupLinearHom (basisMatrixAut (b j)
        (actualInertiaSubmoduleAction P R (M j) (x.symm (x g))))).toLinearMap = _
      rw [x.symm_apply_apply]
      rfl
    exact (simpleRepresentation_iff_of_surjective x.toMonoidHom x.surjective T).mp (hT.symm ▸ h)
  · intro j
    have hU : U j ≠ ⊥ := by
      intro h
      apply (isSimpleModule_iff_isAtom.mp (hM j)).1
      apply actualInertiaSubmodule_injective P R
      change U j = actualInertiaSubmodule P R ⊥
      rw [h]
      unfold actualInertiaSubmodule
      simp
    let : Nontrivial (U j) := Submodule.nontrivial_iff_ne_bot.mpr hU
    exact ⟨⟨0, Module.finrank_pos⟩⟩
  · intro g
    have h := hC g
    change basisMatrixAut β (R g) * C =
      C * dependentBlockDiagonalGL D (fun j => τ j g) at h
    exact h


end NewProof.Local.Orbit
end


/- MainNumberFiveSecondTameBlocks433.lean, lines 1848–1887 -/
/- Source normalized-inertia-bridge-4331/InertiaMatrixBlocksOverExtension.lean  sha256 cdb318e7fcab12e442762f0a98a8ee60f39abe33241a6b451a05a7d6874c2bad -/
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 480000

namespace NewProof.Local.Orbit

open Matrix LiftingCharZero.TameJordan
open scoped MatrixGroups

universe u

variable {k K Γ I : Type u} [Field k] [Field K] [Algebra k K]
variable [Group Γ] [Finite Γ] [Fintype I] [DecidableEq I]
variable (p : ℕ) [CharP K p]

/-- A finite prime-to-coefficient group action admits a simple matrix
block decomposition over the chosen coefficient extension. Its
original matrices after scalar extension agree with an explicit
reindexing and conjugation of the actual simple block matrices. -/
theorem inertia_matrix_blocks_over_extension
    (ρ : Γ →* GL I k) (hord : ¬ p ∣ Nat.card Γ) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (q : I ≃ (Σ j, Fin (d j)))
      (C : GL (Σ j, Fin (d j)) K) (τ : ∀ j, Γ →* GL (Fin (d j)) K),
      (∀ j, IsSimpleModule (MonoidAlgebra K Γ)
        (constituentAsRepresentation ((matrixGroupLinearHom (R := K)).comp (τ j))).asModule) ∧
      (∀ j, Nonempty (Fin (d j))) ∧
      ∀ g, GeneralLinearGroup.map (algebraMap k K) (reindexMatrixGL q (ρ g)) * C =
        C * dependentBlockDiagonalGL (fun j => Fin (d j)) (fun j => τ j g) := by
  obtain ⟨n,d,q,C,τ,hS,hN,hC⟩ := inertia_matrix_blocks_in_reindexed_basis (K := K) p ρ hord
  refine ⟨n,d,q,C,τ,hS,hN,fun g => ?_⟩
  have h := hC g
  rw [basisMatrixAut_reindex, basisMatrixAut_standard, ← reindexMatrixGL_map] at h
  exact h


end NewProof.Local.Orbit
end


/- MainNumberFiveSecondTameFrames433.lean, lines 1628–1844 -/
/- Source port-4331/sources/SimpleConstituentInSplitMatrices.lean  sha256 f4e10d288c8bfe392decbc84ff7c84d36b94003403cdbfdfb4ef1e2065d51ea4 -/
noncomputable section
set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 470000

namespace NewProof.Local.Orbit

open Matrix
open scoped MatrixGroups

variable {k G W J : Type*} [Field k] [Group G]
variable [AddCommGroup W] [Module k W] [Fintype J] [DecidableEq J]
variable (D : J → Type*) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]

local notation "Y" => ((Σ j, D j) → k)
local notation "A" => MonoidAlgebra k G

/-- Every original simple embedded constituent of the split block
matrix representation has scalar endomorphisms. A nonzero block
projection gives an actual intertwining equivalence. -/
theorem scalar_simple_constituent_in_split_matrices
    (ρ : G →* GL (Σ j, D j) k) (C : GL (Σ j, D j) k)
    (τ : ∀ j, G →* GL (D j) k)
    (hC : ∀ g, ρ g * C = C * dependentBlockDiagonalGL D (fun j => τ j g))
    (hS : ∀ j, IsSimpleModule A
      (constituentAsRepresentation (matrixGroupLinearHom.comp (τ j))).asModule)
    (schur : ∀ j (F : Module.End k (D j → k)),
      (∀ g x, F (matrixGroupLinearHom (τ j g) x) = matrixGroupLinearHom (τ j g) (F x)) →
      ∃ c : k, F = c • LinearMap.id)
    (η : G →* (W ≃ₗ[k] W))
    [IsSimpleModule (MonoidAlgebra k G) (constituentAsRepresentation η).asModule]
    (ι : W →ₗ[k] Y) (hι : Function.Injective ι)
    (hιη : ∀ g x, ι (η g x) = matrixGroupLinearHom (ρ g) (ι x))
    (F : Module.End k W) (hF : ∀ g x, F (η g x) = η g (F x)) :
    ∃ c : k, F = c • LinearMap.id := by
  classical
  let B (g : G) := dependentBlockDiagonalGL D (fun j => τ j g)
  let v := (matrixGroupLinearHom C⁻¹).toLinearMap.comp ι
  have hv : Function.Injective v := (matrixGroupLinearHom C⁻¹).injective.comp hι
  have hvη (g : G) (x : W) : v (η g x) = matrixGroupLinearHom (B g) (v x) := by
    have hG : C⁻¹ * ρ g = B g * C⁻¹ := eq_mul_inv_iff_mul_eq.mpr (by
      rw [mul_assoc, hC, inv_mul_cancel_left])
    change matrixGroupLinearHom C⁻¹ (ι (η g x)) =
      matrixGroupLinearHom (B g) (matrixGroupLinearHom C⁻¹ (ι x))
    rw [hιη]
    change (matrixGroupLinearHom C⁻¹ * matrixGroupLinearHom (ρ g)) (ι x) =
      (matrixGroupLinearHom (B g) * matrixGroupLinearHom C⁻¹) (ι x)
    rw [← map_mul, ← map_mul]
    rw [hG]
  let f (j : J) : W →ₗ[k] (D j → k) :=
    { toFun := fun x i => v x ⟨j,i⟩
      map_add' := fun x y => funext fun i => congrFun (map_add v x y) ⟨j,i⟩
      map_smul' := fun c x => funext fun i => congrFun (map_smul v c x) ⟨j,i⟩ }
  let e₁ := (constituentAsRepresentation η).asModuleEquiv
  let : Nontrivial (constituentAsRepresentation η).asModule := IsSimpleModule.nontrivial A _
  let : Nontrivial W := e₁.injective.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hNon : ∃ j, f j ≠ 0 := by
    apply Classical.byContradiction
    intro h
    apply hw
    apply hv
    funext a
    obtain ⟨j,i⟩ := a
    have hz : f j = 0 := Classical.byContradiction (fun hj => h ⟨j,hj⟩)
    exact congrFun ((DFunLike.congr_fun hz w).trans
      ((DFunLike.congr_fun hz 0).symm)) i
  obtain ⟨j,hj⟩ := hNon
  let T := matrixGroupLinearHom.comp (τ j)
  have hEq (g : G) (x : W) : f j (η g x) = T g (f j x) := by
    funext i
    change v (η g x) ⟨j,i⟩ = (T g (f j x)) i
    rw [hvη]
    exact dependentBlockDiagonalGL_mulVec D (fun j => τ j g) (v x) j i
  let f₀ : constituentMultiplicity η T := ⟨f j, hEq⟩
  let L := constituentGroupAlgebraHom η T f₀
  let e₂ := (constituentAsRepresentation T).asModuleEquiv
  have hL : L ≠ 0 := by
    intro hn
    apply hj
    apply LinearMap.ext
    intro x
    have he := congrArg e₂ (DFunLike.congr_fun hn (e₁.symm x))
    change e₂ (e₂.symm (f j (e₁ (e₁.symm x)))) = e₂ 0 at he
    rw [e₂.apply_symm_apply, e₁.apply_symm_apply, map_zero] at he
    exact he
  let : IsSimpleModule A (constituentAsRepresentation T).asModule := hS j
  have hBij : Function.Bijective (f j) := by
    have he : (fun x => e₂ (L (e₁.symm x))) = (f j : W → (D j → k)) := by
      funext x
      change e₂ (e₂.symm (f j (e₁ (e₁.symm x)))) = _
      rw [e₂.apply_symm_apply, e₁.apply_symm_apply]
    rw [← he]
    exact e₂.bijective.comp ((LinearMap.bijective_of_ne_zero hL).comp e₁.symm.bijective)
  let e := LinearEquiv.ofBijective (f j) hBij
  let F' := e.toLinearMap.comp (F.comp e.symm.toLinearMap)
  have gEq (g : G) (y : D j → k) : e.symm (T g y) = η g (e.symm y) := by
    apply e.injective
    change e (e.symm (T g y)) = e (η g (e.symm y))
    rw [e.apply_symm_apply]
    exact ((hEq g (e.symm y)).trans (congrArg (T g) (e.apply_symm_apply y))).symm
  have hF' (g : G) (x : D j → k) : F' (T g x) = T g (F' x) := by
    change e (F (e.symm (T g x))) = T g (e (F (e.symm x)))
    rw [gEq, hF]
    exact hEq g (F (e.symm x))
  obtain ⟨c,hc⟩ := schur j F' hF'
  refine ⟨c, ?_⟩
  apply LinearMap.ext
  intro y
  apply e.injective
  have h := DFunLike.congr_fun hc (e y)
  change e (F (e.symm (e y))) = c • e y at h
  rw [e.symm_apply_apply] at h
  change e (F y) = e (c • y)
  rw [map_smul]
  exact h


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ActualInertiaScalarFromSplitMatrices.lean  sha256 17e69ce455830559fbb61b52df3bc0a229f7dfe1d8bb8363167b9eb573e6103c -/
noncomputable section
set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 470000

namespace NewProof.Local.Orbit

open Matrix
open scoped MatrixGroups

variable {k G J : Type*} [Field k] [Group G] [Fintype J] [DecidableEq J]
variable (D : J → Type*) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
variable (P : Subgroup G) (ρ : G →* GL (Σ j, D j) k)

local notation "R" => matrixGroupLinearHom.comp ρ
local notation "A" => MonoidAlgebra k P
local notation "X" => Representation.asModule (constituentAsRepresentation (MonoidHom.comp R P.subtype))

/-- Scalar endomorphisms of all original simple submodules follow
from an actual split matrix decomposition of the original inertia
restriction. The simple submodule need not be one of the selected
matrix blocks. -/
theorem actual_inertia_scalar_from_split_matrices
    (C : GL (Σ j, D j) k) (τ : ∀ j, P →* GL (D j) k)
    (hC : ∀ g : P, ρ g.val * C = C * dependentBlockDiagonalGL D (fun j => τ j g))
    (hS : ∀ j, IsSimpleModule A
      (constituentAsRepresentation (matrixGroupLinearHom.comp (τ j))).asModule)
    (schur : ∀ j (F : Module.End k (D j → k)),
      (∀ g x, F (matrixGroupLinearHom (τ j g) x) = matrixGroupLinearHom (τ j g) (F x)) →
      ∃ c : k, F = c • LinearMap.id)
    (S : Submodule A X) (hSimple : IsSimpleModule A S) :
    let W := actualInertiaSubmodule P R S
    let η := actualInertiaSubmoduleAction P R S
    ∀ F : Module.End k W, (∀ g x, F (η g x) = η g (F x)) →
      ∃ c : k, F = c • (LinearMap.id : Module.End k W) := by
  intro W η F hF
  let : IsSimpleModule A S := hSimple
  let e := actualInertiaSubmoduleGroupAlgebraEquiv P R S
  let : IsSimpleModule A (constituentAsRepresentation η).asModule := IsSimpleModule.congr (N := ↥S) e
  exact scalar_simple_constituent_in_split_matrices D (ρ.comp P.subtype) C τ hC hS schur
    η W.subtype W.subtype_injective (fun _ _ => rfl) F hF


end NewProof.Local.Orbit
end

/- Source port-4331/sources/ActualLocalFiniteImageSplittingForTameOrbitRecords433.lean  sha256 1e802fdef59d822682a0214acfcaf5b2731acf90c58f2c7632abd3c46c344306 -/
noncomputable section
namespace NewProof.Local.Orbit

open LiftingCharZero.TameJordan Matrix
open scoped MatrixGroups

set_option Elab.async false
set_option maxHeartbeats 11000000
set_option synthInstance.maxHeartbeats 500000

variable {k G Γ J : Type} [Field k] [Group G] [Group Γ] [Fintype J] [DecidableEq J]
variable (D : J → Type) [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
variable (P : Subgroup G) (ρ : G →* GL (Σ j, D j) k)

/-- Pull the given split blocks of the literal finite inertia image back to
the original inertia subgroup. This yields the scalar commutant condition
on every actual simple submodule needed by the orbit assembly. -/
theorem scalarConstituentsOnOriginalInertiaFromItsFiniteSplitImage433
    (q : P →* Γ) (onto : Function.Surjective q)
    (C : GL (Σ j, D j) k) (τ : ∀ j, Γ →* GL (D j) k)
    (reads : ∀ g : P, ρ g.val * C = C * dependentBlockDiagonalGL D (fun j => τ j (q g)))
    (simple : ∀ j, IsSimpleModule (MonoidAlgebra k Γ)
      (constituentAsRepresentation (matrixGroupLinearHom.comp (τ j))).asModule)
    (scalar : ∀ j (F : Module.End k (D j → k)),
      (∀ u x, F (matrixGroupLinearHom (τ j u) x) = matrixGroupLinearHom (τ j u) (F x)) →
      ∃ c : k, F = c • LinearMap.id) :
    OriginalInertiaHasScalarConstituents433 P (matrixGroupLinearHom.comp ρ) := by
  let blocks (j : J) := (τ j).comp q
  have onP (j : J) : IsSimpleModule (MonoidAlgebra k P)
      (constituentAsRepresentation (matrixGroupLinearHom.comp (blocks j))).asModule := by
    exact (simpleRepresentation_iff_of_surjective q onto
      (constituentAsRepresentation (matrixGroupLinearHom.comp (τ j)))).mpr (simple j)
  have schur (j : J) (F : Module.End k (D j → k))
      (commutes : ∀ u x, F (matrixGroupLinearHom (blocks j u) x) =
        matrixGroupLinearHom (blocks j u) (F x)) : ∃ c : k, F = c • LinearMap.id := by
    apply scalar j F
    intro u x
    obtain ⟨g,rfl⟩ := onto u
    exact commutes g x
  intro S isSimple
  exact actual_inertia_scalar_from_split_matrices D P ρ C blocks reads onP schur S isSimple

end NewProof.Local.Orbit
end
