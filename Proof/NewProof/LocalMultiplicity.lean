module

public import NewProof.LocalTame
public import NewProof.LocalNorm
public import OriginalJordanBasis
public import RepeatedJordanFrobeniusLift
public import ActualRepeatedJordanUnipotent

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Multiplicity representations in §4.1. The matrix input is the
verified normalized substitution and centralizer calculation from
RepeatedJordanFrobeniusLift. The passage from finite tame presentations
to continuous representations uses LocalTame. -/
noncomputable section
namespace NewProof.Local
open Matrix Graded IsLocalRing LiftingCharZero.TameJordan TameJordanCentralizerDet
open scoped MatrixGroups

variable {G R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] [TopologicalSpace R]
  [∀ n, Finite (trunc (maximalIdeal R) n)] [Finite (ResidueField R)]
  {p q : ℕ} {φ τ : G} {P : Subgroup G} {t : (ResidueField R)ˣ →* Rˣ}
local notation "M" => maximalIdeal R
local notation "k₀" => ResidueField R

theorem PrimaryTame.jordan_frame (u : PrimaryTame P φ τ p q) (hi : IsAdic M)
    (hp : (p:R) ∈ M) (ht : ∀ x, residue R (t x).val = x.val) (hn : NormChoice t q)
    {n : ℕ} {m : Fin n → ℕ} {A : G →* GL (Index m) k₀}
    (ha : IsLocallyConstant A) (hu : P ≤ A.ker) (hτ : A τ = repeatedJordanUnipotent k₀ m) :
    ∃ U : G →* GL (Index m) R, Continuous U ∧ P ≤ U.ker ∧
      U τ = repeatedJordanUnipotent R m ∧
      (GeneralLinearGroup.map (residue R)).comp U = A ∧
      ∀ g, GeneralLinearGroup.det (U g) = t (GeneralLinearGroup.det (A g)) := by
  obtain ⟨w,δ,hnorm,hδ,_⟩ := hn
  have hX : (A φ).val * (1 + shiftMatrix (m:=m) 1) =
      (1 + shiftMatrix (m:=m) 1)^q * (A φ).val := by
    have h := congrArg Units.val (mul_inv_eq_iff_eq_mul.mp (u.rel A hu))
    change (A φ).val * (A τ).val = (A τ).val^q * (A φ).val at h
    rwa [hτ,repeatedJordanUnipotent_val] at h
  obtain ⟨X,hred,hrel,hdet⟩ := lift_Frobenius_in_Jordan_frame m (residue R)
    residue_surjective (fun x h => isUnit_of_map_unit (residue R) x h) t
    (fun x => Units.ext (ht x)) q w δ hnorm hδ (A φ) hX
  let T := repeatedJordanUnipotent R m
  have hr : X*T*X⁻¹ = T^q := by
    apply mul_inv_eq_iff_eq_mul.mpr
    apply Units.ext
    change X.val * (repeatedJordanUnipotent R m).val =
      (repeatedJordanUnipotent R m).val^q * X.val
    rwa [repeatedJordanUnipotent_val]
  have hτ' : GeneralLinearGroup.map (residue R) T = A τ :=
    (repeatedJordanUnipotent_map R m (residue R)).trans hτ.symm
  obtain ⟨U,hc,hP,_,hT,h⟩ := u.integral hi hp t ha hu hred hτ' hdet
    (by rw [hτ,repeatedJordanUnipotent_det,repeatedJordanUnipotent_det,map_one]) hr
  exact ⟨U,hc,hP,hT,DFunLike.ext _ _ fun g => (h g).1,fun g => (h g).2⟩

section Basis
variable {k V I : Type} [Field k] [AddCommGroup V] [Module k V] [Fintype I] [DecidableEq I]

/-- Coordinate representation in a chosen basis of the original multiplicity space. -/
def inBasis (b : Module.Basis I k V) : (V ≃ₗ[k] V) →* GL I k :=
  (Units.map (LinearMap.toMatrixAlgEquiv b).toMonoidHom).comp
    (LinearMap.GeneralLinearGroup.generalLinearEquiv k V).symm.toMonoidHom

theorem inBasis_det (b : Module.Basis I k V) (g : V ≃ₗ[k] V) :
    GeneralLinearGroup.det (inBasis b g) = LinearEquiv.det g := by
  apply Units.ext
  change (LinearMap.toMatrix b b g.toLinearMap).det = (LinearEquiv.det g).val
  rw [LinearMap.det_toMatrix,LinearEquiv.coe_det]

end Basis

variable {V : Type} [AddCommGroup V] [Module (ResidueField R) V] [Module.Finite (ResidueField R) V]
  [Fact p.Prime] [CharP (ResidueField R) p]

theorem PrimaryTame.multiplicity (u : PrimaryTame P φ τ p q) (hi : IsAdic M)
    (ht : ∀ x, residue R (t x).val = x.val) (hn : NormChoice t q)
    {A : G →* (V ≃ₗ[k₀] V)} (ha : IsLocallyConstant A) (hu : P ≤ A.ker) :
    ∃ (n : ℕ) (m : Fin n → ℕ) (b : Module.Basis (Index m) k₀ V) (U : G →* GL (Index m) R),
      Continuous U ∧ P ≤ U.ker ∧ U τ = repeatedJordanUnipotent R m ∧
      (GeneralLinearGroup.map (residue R)).comp U = (inBasis b).comp A ∧
      ∀ g, GeneralLinearGroup.det (U g) = t (LinearEquiv.det (A g)) := by
  classical
  have hp : (p:R) ∈ M := by
    rw [← residue_eq_zero_iff,map_natCast]; exact CharP.cast_eq_zero k₀ p
  let : Finite V := Module.finite_of_finite k₀
  let : Finite (V ≃ₗ[k₀] V) := Finite.of_injective (fun e => (e : V → V)) DFunLike.coe_injective
  obtain ⟨d,hd⟩ := u.primary A ha hu
  have he := congrArg (LinearEquiv.automorphismGroup.toLinearMapMonoidHom
    (R:=k₀) («M»:=V)) hd
  rw [map_pow,map_one] at he
  have hpw : (A τ).toLinearMap^(p^d) = 1 := he
  let N := (A τ).toLinearMap - 1
  have hN : IsNilpotent N :=
    ⟨p^d,residual_p_power_is_unipotent (k:=k₀) (Fact.out : p.Prime) _ hpw⟩
  obtain ⟨n,m,b,hb⟩ := exists_originalRepeatedJordanBasis N hN
  let B := (inBasis b).comp A
  have hτ : B τ = repeatedJordanUnipotent k₀ m := by
    apply Units.ext
    change LinearMap.toMatrix b b (A τ).toLinearMap = (repeatedJordanUnipotent k₀ m).val
    rw [repeatedJordanUnipotent_val,← hb,← (show LinearMap.toMatrix b b (1 : Module.End k₀ V)
      = 1 from (LinearMap.toMatrixAlgEquiv b).map_one),← map_add]
    congr 1
    dsimp [N]; abel
  have hP : P ≤ B.ker := by
    intro x hx
    simp [B,MonoidHom.mem_ker.mp (hu hx)]
  obtain ⟨U,hc,hPU,hT,hr,hs⟩ := u.jordan_frame hi hp ht hn (ha.comp (inBasis b)) hP hτ
  exact ⟨n,m,b,U,hc,hPU,hT,hr,fun g => (hs g).trans (congrArg t (inBasis_det b (A g)))⟩

end NewProof.Local
