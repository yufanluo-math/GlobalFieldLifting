module

public import MarkedToralLocalTate433

@[expose] public section


/-! The very same unramified character in the local Tate invariant descends
through every tame quotient killing only inertia. We also spell out its
actual square-valued degree-one cocycle at every group element. -/
noncomputable section
namespace LiftingAudit
open CategoryTheory GroundTheory.ProfCoh GroundTheory.LocalField ValuativeRel Matrix TruncatedPolynomialCube433
attribute [local instance 2000] Rep.hV2
set_option Elab.async false
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 1200000
set_option hygiene false
variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
local notation "G" => Gal(Ω / K)
variable (p : ℕ+)
local notation "uc" => seedUnramifiedScalarCocycle (K := K) (Ω := Ω) p
local notation "u" => localUnramifiedScalar (K := K) (Ω := Ω) p

theorem markedToral_unramifiedDescends433 {T : Type} [Group T] [TopologicalSpace T]
    (q : G →* T) (hq : Topology.IsQuotientMap q) (hk : ∀ g : G, q g=1 → g ∈ inertiaGroup K Ω) :
    ∃ w : T → ZMod p, IsLocallyConstant w ∧ (∀ x y, w (x*y)=w x+w y) ∧
      ∀ g, w (q g) = zmodCocycleHom uc g := by
  let choose := fun g : T => Classical.choose (hq.surjective g)
  have preimage (g : T) : q (choose g) = g := Classical.choose_spec (hq.surjective g)
  let w := fun g : T => u (choose g)
  have equalFiber (g h : G) (heq : q g = q h) : u g = u h := by
    have hre : q (g⁻¹*h)=1 := by rw [map_mul, map_inv, heq, inv_mul_cancel]
    have hz := localUnramifiedScalar_inertia p (g⁻¹*h) (hk _ hre)
    have hh := localUnramifiedScalar_mul p g (g⁻¹*h)
    rw [mul_inv_cancel_left, hz, add_zero] at hh
    exact hh.symm
  have hw (g : G) : w (q g) = u g := equalFiber _ _ (preimage (q g))
  have hcomp : w ∘ q = u := funext hw
  refine ⟨w,?_,?_,fun g => (hw g).trans (seedUnramifiedScalarCocycle_value p g).symm⟩
  · intro U
    apply hq.isOpen_preimage.mp
    change IsOpen ((w ∘ q) ⁻¹' U)
    rw [hcomp]
    exact localUnramifiedScalar_locallyConstant p U
  · intro x y
    obtain ⟨g,rfl⟩ := hq.surjective x
    obtain ⟨h,rfl⟩ := hq.surjective y
    rw [← map_mul, hw, hw, hw, localUnramifiedScalar_mul]

variable [Fact (p : ℕ).Prime] {k I : Type} [Field k] [Fintype I] [DecidableEq I] [CharP k p]
  (r : G →* GL I (Square k)) [Fact (IsLocallyConstant r)]
  (hs : ∀ g : G, squareMatrixResidual433 k I (r g) = 1)
local notation "E" => nativeSquareTraceZeroRep433 r
local notation "sl" => LinearMap.ker (Matrix.traceLinearMap I k k)
local notation "t" C:arg => (nativeSquareTraceZeroIncl433 r).hom C
local notation "S" => zmodRep.{0} G p
local instance : IsDiscreteRep E := nativeSquareTraceZeroRep_isDiscrete433 r Fact.out

omit [Fact (p : ℕ).Prime] in
theorem markedToral_actualCocycleValue433 (C : sl) (g : G) :
    let f := seedScalarCoefficientHom (p : ℕ) (t C) (markedToralBottom_primeTorsion433 p r C) (markedToralBottom_fixed433 r hs C)
    degreeOneCocycleValue E (HomologicalComplex.cyclesMap (cochainsMap f) 1 uc) g = t ((zmodCocycleHom uc g).val • C) := by
  dsimp only
  rw [degreeOneCocycleValue, cochainOf_cocycleι_cyclesMap]
  change (seedScalarCoefficientHom (p : ℕ) (t C) _ _).hom (ULift.up (zmodCocycleHom uc g)) = _
  rw [seedScalarCoefficientHom_apply, map_nsmul]

#print axioms markedToral_unramifiedDescends433
#print axioms markedToral_actualCocycleValue433
end LiftingAudit
