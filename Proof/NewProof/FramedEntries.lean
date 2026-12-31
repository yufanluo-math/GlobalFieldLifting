module

public import FramedArtinPowerSeriesEvaluations433
public import AdicArtinMapContinuity433
public import Mathlib.RingTheory.MvPowerSeries.Inverse

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Carrying the affine entry formulas through the Artin evaluations

This refines the construction of FramedGeneratorMatricesOverTheOriginalPowerSeries433.
We allow any array of lifts of the residual entries and keep the resulting
identities in the conclusion.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries Matrix IsLocalRing LiftingCharZero.PadicFixedDeterminant
open scoped MvPowerSeries.WithPiTopology

universe u

variable {W k G n : Type u} [CommRing W] [IsLocalRing W] [Field k] [Group G]
    [Fintype n] [DecidableEq n] {r : W →+* k} {T : Finset G} {β : G →* GL n k}

abbrev Coord (T : Finset G) (n : Type u) := T × n × n

def matEntry {A : Type*} [CommRing A] (ρ : G →* GL n A) (j : Coord T n) : A :=
  (ρ j.1.val : Matrix n n A) j.2.1 j.2.2

def affineEntry (c : Coord T n → W) (j : Coord T n) : MvPowerSeries (Coord T n) W :=
  C (c j) + X j

def raw (c : Coord T n → W) (t : T) : Matrix n n (MvPowerSeries (Coord T n) W) :=
  Matrix.of fun a b => affineEntry c (t,a,b)

theorem invertible_raw {c : Coord T n → W}
    (hc : ∀ j, r (c j) = matEntry β j)
    (hk : RingHom.ker r = maximalIdeal W) (t : T) :
    IsUnit (raw c t).det := by
  have red : (raw c t).map (r.comp constantCoeff) = (β t.val : Matrix n n k) := by
    ext a b
    change r (constantCoeff (C (c (t,a,b)) + X (t,a,b))) = _
    rw [map_add,constantCoeff_C,constantCoeff_X,add_zero]
    exact hc (t,a,b)
  apply isUnit_iff_constantCoeff.mpr
  by_contra h
  have hv := (mem_maximalIdeal _).mpr h
  rw [← hk,RingHom.mem_ker] at hv
  change (r.comp constantCoeff) (raw c t).det = 0 at hv
  rw [RingHom.map_det] at hv
  change ((raw c t).map (r.comp constantCoeff)).det = 0 at hv
  exact (β t.val).det_ne_zero (red ▸ hv)

variable [TopologicalSpace G] [UniformSpace W] [IsUniformAddGroup W]
    [IsTopologicalRing W] [Finite k]

theorem affine_matrices {c : Coord T n → W}
    (hc : ∀ j, r (c j) = matEntry β j)
    (hk : RingHom.ker r = maximalIdeal W)
    (cr : IsLocallyConstant r) (had : IsAdic (maximalIdeal W)) :
    ∃ M : T → GL n (MvPowerSeries (Coord T n) W),
      (∀ j : Coord T n, (M j.1 : Matrix n n _) j.2.1 j.2.2 = affineEntry c j) ∧
      ∀ (A : FramedArtinTarget433 r) (ρ : FramedArtinLift433 A β),
        ∃! f : MvPowerSeries (Coord T n) W →ₐ[W] A.carrier, Continuous f ∧
          A.residue.comp f.toRingHom = r.comp constantCoeff ∧
          ∀ t : T, GeneralLinearGroup.map f.toRingHom (M t) = ρ.val t.val := by
  let M (t : T) := GeneralLinearGroup.mk'' (raw c t) (invertible_raw hc hk t)
  refine ⟨M,fun _ => rfl,?_⟩
  intro A ρ
  let a (j : Coord T n) := matEntry ρ.val j - algebraMap W A.carrier (c j)
  have ha (j) : a j ∈ maximalIdeal A.carrier := by
    rw [← A.ker_residue,RingHom.mem_ker]
    unfold a
    rw [map_sub,sub_eq_zero]
    exact ((GeneralLinearGroup.ext_iff _ _).mp (DFunLike.congr_fun ρ.property.2 j.1.val)
      j.2.1 j.2.2).trans ((DFunLike.congr_fun A.scalar_residue (c j)).trans (hc j)).symm
  have hf := continuous_adic_to_Artin_of_residue_square433 (algebraMap W A.carrier)
    had r A.residue hk A.ker_residue A.scalar_residue
  obtain ⟨f,⟨cf,rf,xf⟩,uniq⟩ := framedArtinPowerSeries_evaluation433 r A a ha hf cr
  have calcEntry (g : MvPowerSeries (Coord T n) W →ₐ[W] A.carrier) (j : Coord T n) :
      g (affineEntry c j) = matEntry ρ.val j ↔ g (X j) = a j := by
    rw [affineEntry,map_add,show g (C (c j)) = _ from g.commutes (c j),add_comm]
    exact eq_sub_iff_add_eq.symm
  refine ⟨f,⟨cf,rf,?_⟩,?_⟩
  · intro t
    apply GeneralLinearGroup.ext
    exact fun u v => (calcEntry f (t,u,v)).mpr (xf _)
  · rintro g ⟨cg,rg,eg⟩
    refine uniq g ⟨cg,rg,fun j => (calcEntry g j).mp ?_⟩
    exact (GeneralLinearGroup.ext_iff _ _).mp (eg j.1) j.2.1 j.2.2

#print axioms affine_matrices
end NewProof.Framed
