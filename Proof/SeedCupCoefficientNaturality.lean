module

public import MarkedCharacterSquareCup
public import TrivialDegreeOneCoordinates

@[expose] public section


/-! Naturality of the native cup product along the marked scalar
inclusions into the actual local coefficient modules. -/

noncomputable section

namespace LiftingAudit

open CategoryTheory MonoidalCategory GroundTheory.ProfCoh
open scoped TensorProduct

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option hygiene false

variable {G : Type} [Group G] (n : ℕ) [NeZero n]

local notation "S" => zmodRep.{0} G n

private def seedCoefficientAddMap {X : Rep.{0} (ULift.{0} ℤ) G} (x : X) (hnx : n • x = 0) :
    ZMod n →+ X :=
  ZMod.lift n ⟨zmultiplesHom X x, by
    change (n : ℤ) • x = 0
    exact (natCast_zsmul x n).trans hnx⟩

private theorem seedCoefficientAddMap_apply {X : Rep.{0} (ULift.{0} ℤ) G} (x : X) (hnx : n • x = 0)
    (r : ZMod n) : seedCoefficientAddMap n x hnx r = r.val • x := by
  let m : ℤ := r.val
  have hm : (m : ZMod n) = r := by
    dsimp [m]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  calc
    _ = seedCoefficientAddMap n x hnx (m : ZMod n) := congrArg _ hm.symm
    _ = m • x := ZMod.lift_coe n _ m
    _ = r.val • x := natCast_zsmul x _

def seedScalarCoefficientHom {X : Rep.{0} (ULift.{0} ℤ) G} (x : X)
    (hnx : n • x = 0) (hfix : ∀ g : G, X.ρ g x = x) : (S) ⟶ X :=
  let f : (S) →+ X := (seedCoefficientAddMap n x hnx).comp
    (AddEquiv.ulift : ULift.{0} (ZMod n) ≃+ ZMod n).toAddMonoidHom
  Rep.ofHom ⟨{ toFun := f
               map_add' := map_add f
               map_smul' := fun a z => by
                 cases a with
                 | up m =>
                   have hm : (ULift.up m : ULift.{0} ℤ) = (m : ULift.{0} ℤ) := by
                     ext
                     simp
                   simp only [RingHom.id_apply]
                   rw [hm, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul] }, by
    intro g
    apply LinearMap.ext
    intro z
    change seedCoefficientAddMap n x hnx z.down = X.ρ g (seedCoefficientAddMap n x hnx z.down)
    rw [seedCoefficientAddMap_apply, map_nsmul, hfix]⟩

theorem seedScalarCoefficientHom_apply {X : Rep.{0} (ULift.{0} ℤ) G} (x : X)
    (hnx : n • x = 0) (hfix : ∀ g : G, X.ρ g x = x) (r : ZMod n) :
    (seedScalarCoefficientHom n x hnx hfix).hom (ULift.up r) = r.val • x :=
  seedCoefficientAddMap_apply n x hnx r

theorem seedScalarCoefficientHom_one {X : Rep.{0} (ULift.{0} ℤ) G} (x : X)
    (hnx : n • x = 0) (hfix : ∀ g : G, X.ρ g x = x) :
    (seedScalarCoefficientHom n x hnx hfix).hom (ULift.up 1) = x := by
  rw [seedScalarCoefficientHom_apply]
  by_cases hn : n = 1
  · have hx : x = 0 := by simpa only [hn, one_nsmul] using hnx
    rw [hx, nsmul_zero]
  · rw [ZMod.val_one'' hn, one_nsmul]

theorem seedScalar_eq_smul_one (x : S) :
    x = (ULift.up (x.down.val : ℤ) : ULift.{0} ℤ) • (ULift.up 1 : S) := by
  apply ULift.ext
  change x.down = (x.down.val : ℤ) • (1 : ZMod n)
  rw [natCast_zsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

omit [NeZero n] in
private theorem seedScalarAnn (x : S) : n • x = 0 := nsmul_zmodRep_eq_zero G n x

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem seedScalarCup_naturality
    {X Y Z : Rep.{0} (ULift.{0} ℤ) G} [IsDiscreteRep X] [IsDiscreteRep Y] [IsDiscreteRep Z]
    (hn : n ≠ 1) (μ : X ⊗ Y ⟶ Z) (x : X) (y : Y) (hnx : n • x = 0) (hny : n • y = 0)
    (hx : ∀ g : G, X.ρ g x = x) (hy : ∀ g : G, Y.ρ g y = y)
    (f : (S) ⟶ Z) (hf : f.hom (ULift.up 1) = μ.hom (x ⊗ₜ[ULift.{0} ℤ] y))
    (u t : cohomology (S) 1) :
    cupPairing μ (show 1 + 1 = 2 from rfl)
      (cohomologyMap (seedScalarCoefficientHom n x hnx hx) 1 u)
      (cohomologyMap (seedScalarCoefficientHom n y hny hy) 1 t) =
    cohomologyMap f 2 (markedScalarCup n u t) := by
  let L := (seedScalarCoefficientHom n x hnx hx ⊗ₘ seedScalarCoefficientHom n y hny hy) ≫ μ
  let R := (zmodMulPairing n (S) (seedScalarAnn n)) ≫ f
  have hbase : L.hom ((ULift.up 1 : S) ⊗ₜ[ULift.{0} ℤ] (ULift.up 1 : S)) =
      R.hom ((ULift.up 1 : S) ⊗ₜ[ULift.{0} ℤ] (ULift.up 1 : S)) := by
    change μ.hom ((seedScalarCoefficientHom n x hnx hx).hom (ULift.up 1) ⊗ₜ[ULift.{0} ℤ]
        (seedScalarCoefficientHom n y hny hy).hom (ULift.up 1)) =
      f.hom ((zmodMulPairing n (S) (seedScalarAnn n)).hom
         ((ULift.up 1 : S) ⊗ₜ[ULift.{0} ℤ] (ULift.up 1 : S)))
    rw [seedScalarCoefficientHom_one, seedScalarCoefficientHom_one, zmodMulPairing_tmul, ZMod.cast_eq_val,
      ZMod.val_one'' hn, Nat.cast_one, one_zsmul, hf]
  have hem : L = R := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply TensorProduct.ext'
    intro a b
    change L.hom (a ⊗ₜ[ULift.{0} ℤ] b) = R.hom (a ⊗ₜ[ULift.{0} ℤ] b)
    have hs : Function.Surjective (fun m : ℤ =>
        ((ULift.up m : ULift.{0} ℤ) • (ULift.up 1 : S) : S)) := by
      intro (z : S)
      exact ⟨z.down.val, (seedScalar_eq_smul_one n z).symm⟩
    obtain ⟨p, rfl⟩ := hs a
    obtain ⟨q, rfl⟩ := hs b
    change L.hom.toLinearMap (((ULift.up p : ULift.{0} ℤ) • (ULift.up 1 : S)) ⊗ₜ[ULift.{0} ℤ]
        ((ULift.up q : ULift.{0} ℤ) • (ULift.up 1 : S))) =
      R.hom.toLinearMap (((ULift.up p : ULift.{0} ℤ) • (ULift.up 1 : S)) ⊗ₜ[ULift.{0} ℤ]
        ((ULift.up q : ULift.{0} ℤ) • (ULift.up 1 : S)))
    rw [TensorProduct.smul_tmul_smul, L.hom.toLinearMap.map_smul, R.hom.toLinearMap.map_smul]
    have hbase' : L.hom.toLinearMap ((ULift.up 1 : S) ⊗ₜ[ULift.{0} ℤ] (ULift.up 1 : S)) =
        R.hom.toLinearMap ((ULift.up 1 : S) ⊗ₜ[ULift.{0} ℤ] (ULift.up 1 : S)) := hbase
    rw [hbase']
  rw [cupPairing_cohomologyMap, markedScalarCup, cohomologyMap_cupPairing]
  exact congrArg (fun m => cupPairing m (show 1 + 1 = 2 from rfl) u t) hem

#print axioms seedScalarCoefficientHom_apply
#print axioms seedScalarCup_naturality

end LiftingAudit
