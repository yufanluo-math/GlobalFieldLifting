module

public import MarkedToralIntegralFamily433
public import MarkedToralModifiedLocalPlan433
public import MarkedToralUnramifiedDescent433

@[expose] public section


/-! The genuine difference of the two reduced tame plans is, at every
local group element, the exponential of the marked unramified character
times the Frobenius increment. -/
noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option hygiene false
variable {A : Type*} [AddCommGroup A] (p : ℕ) [NeZero p]

private def markedToralScalarLine433 (X : A) (hX : p • X=0) : ZMod p →+ A :=
  ZMod.lift p ⟨zmultiplesHom A X, (natCast_zsmul X p).trans hX⟩

private theorem markedToralScalarLine_value433 (X : A) (hX : p • X=0) (z : ZMod p) :
    markedToralScalarLine433 p X hX z = z.val • X := by
  have hz : ((z.val : ℤ) : ZMod p) = z := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  calc
    _ = markedToralScalarLine433 p X hX ((z.val : ℤ) : ZMod p) := congrArg _ hz.symm
    _ = (z.val : ℤ) • X := ZMod.lift_coe p _ _
    _ = z.val • X := natCast_zsmul X _

variable {G O I : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommRing O] [Fintype I] [DecidableEq I] (π : O) (d : ℕ)
local notation "B" => PrincipalAdicQuotient π 1
local notation "R" => PrincipalAdicQuotient π ((d+1)+1)
local notation "red" => GeneralLinearGroup.map (n := I) (principalAdicReduce π (Nat.le_add_left 1 (d+1)))
local notation "E" => principalMatrixExp (ι := I) π (d+1) 1 (show 1 ≤ d+1 by omega)
local notation "Mat" => Matrix I I B

theorem markedToral_planDifference433 (hp : p≠1) {Q : ℕ} (tame : StandardTamePresentation.Presentation.{0,0} G Q)
    (P P' : G →* GL I R) (hP : IsLocallyConstant P) (hP' : IsLocallyConstant P') (hSplit : ∀ g, red (P g)=1)
    (X : Mat) (hX : p • X = 0)
    (hφ : P' tame.phi = E (Multiplicative.ofAdd X)*P tame.phi) (hτ : P' tame.tau=P tame.tau)
    (w : G → ZMod p) (hcont : IsLocallyConstant w) (hmul : ∀ x y, w (x*y) = w x + w y)
    (hφw : w tame.phi = 1) (hτw : w tame.tau = 0) :
    ∀ g, P' g * (P g)⁻¹ = E (Multiplicative.ofAdd ((w g).val • X)) := by
  let : TopologicalSpace (GL I R) := ⊥
  let : DiscreteTopology (GL I R) := ⟨rfl⟩
  let l := markedToralScalarLine433 p X hX
  let f := fun a : ZMod p => E (Multiplicative.ofAdd (l a))
  have add (a b : ZMod p) : f (a+b)=f a*f b := by
    dsimp only [f]
    rw [map_add]
    exact map_mul E _ _
  have z : f 0=1 := by change E (Multiplicative.ofAdd (l 0))=1; rw [map_zero]; exact map_one E
  have o : f 1 = E (Multiplicative.ofAdd X) := by
    change E (Multiplicative.ofAdd (markedToralScalarLine433 p X hX 1)) = _
    rw [markedToralScalarLine_value433, ZMod.val_one'' hp, one_nsmul]
  have w1 : w 1=0 := by
    have he := hmul 1 1
    rw [mul_one] at he
    exact add_left_cancel ((he.symm).trans (add_zero (w 1)).symm)
  have central (g : G) (b : ZMod p) : P g * f b = f b * P g := by
    have h := principalMatrixExp_conjugation π (d+1) 1 (show 1 ≤ d+1 by omega) (P g) (l b)
    simpa only [hSplit, inv_one, Units.val_one, one_mul, mul_one] using h
  let candidate : G →* GL I R := {
    toFun g := f (w g)*P g
    map_one' := by rw [w1, z, map_one, one_mul]
    map_mul' g h := by
      rw [hmul, add, map_mul]
      calc
        (f (w g)*f (w h))*(P g*P h) = f (w g)*(f (w h)*P g)*P h := by group
        _ = (f (w g)*P g)*(f (w h)*P h) := by rw [← central]; group }
  have he : P' = candidate := by
    apply tame.hom_unique _ _ _ hP'.continuous ((hcont.comp f).continuous.mul hP.continuous)
    · change P' tame.phi = f (w tame.phi)*P tame.phi
      rw [hφw, o, hφ]
    · change P' tame.tau = f (w tame.tau)*P tame.tau
      rw [hτw, z, one_mul, hτ]
  intro g
  rw [he]
  change (f (w g)*P g)*(P g)⁻¹ = _
  rw [mul_assoc, mul_inv_cancel, mul_one]
  exact congrArg (fun x : Mat => E (Multiplicative.ofAdd x)) (markedToralScalarLine_value433 p X hX (w g))

omit [Fintype I] [DecidableEq I] [NeZero p] in
theorem markedToral_residueAnnihilated433 {k : Type} [Field k] [CharP k p]
    (e : B ≃+* k) (X : Mat) : p • X = 0 := by
  apply Matrix.ext
  intro i j
  change p • X i j = 0
  apply e.injective
  rw [map_nsmul, map_zero, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

#print axioms markedToral_planDifference433
#print axioms markedToral_residueAnnihilated433
end LiftingAudit
