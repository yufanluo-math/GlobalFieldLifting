module

public import PrincipalTraceZeroRep
public import TraceZeroCoefficientExact
public import GroundTheory.ProfiniteCohomology.ContinuousCochains.LongExactSequence

@[expose] public section


/-! The literal coefficient sequence of the trace-zero Galois modules
is exact as a sequence of discrete representations and of cochains. -/

noncomputable section

namespace LiftingAudit

open Matrix CategoryTheory GroundTheory.ProfCoh

attribute [local instance 2000] Rep.hV2
set_option maxSynthPendingDepth 1
set_option maxHeartbeats 500000

variable {R ι G : Type} [CommRing R] [Fintype ι] [DecidableEq ι] [Group G]

private def uliftIntLinear {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    A →ₗ[ULift.{0} ℤ] B where
  toFun := f
  map_add' := map_add f
  map_smul' n x := by cases n with | up i => exact map_zsmul f i x

def traceZeroRepMap {S : Type} [CommRing S] (f : R →+* S) (P : G →* GL ι R) :
    traceZeroRep P ⟶ traceZeroRep ((GeneralLinearGroup.map f).comp P) :=
  Rep.ofHom ⟨uliftIntLinear (traceZeroMap f), fun g => LinearMap.ext fun X => Subtype.ext (by
    change f.mapMatrix ((P g).val * X.val * ((P g)⁻¹).val) =
      (f.mapMatrix (P g).val) * f.mapMatrix X.val * f.mapMatrix ((P g)⁻¹).val
    rw [map_mul, map_mul])⟩

variable (π : R) (a b : ℕ) (P : G →* GL ι (PrincipalAdicQuotient π (a + b)))

local notation "p" => (principalAdicReduce π (Nat.le_add_right a b))
local notation "r" => (principalAdicReduce π (Nat.le_add_left b a))
def principalTraceZeroRepShift : traceZeroRep ((GeneralLinearGroup.map r).comp P) ⟶ traceZeroRep P :=
  Rep.ofHom ⟨uliftIntLinear (principalTraceZeroShift π a b), fun g => LinearMap.ext fun X => Subtype.ext (by
    let A := P g
    change principalMatrixShift π a b (((r).mapMatrix A.val * X.val) * (r).mapMatrix (A⁻¹).val) =
      A.val * principalMatrixShift π a b X.val * (A⁻¹).val
    rw [principalMatrixShift_commute_left, principalMatrixShift_commute_right])⟩

def principalTraceZeroRepSequence : ShortComplex (Rep (ULift.{0} ℤ) G) :=
  ShortComplex.mk (principalTraceZeroRepShift π a b P) (traceZeroRepMap p P) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    exact Matrix.ext fun i j => principalAdicShift_reduce π a b (X.val i j))

variable [IsDomain R]

theorem principalTraceZeroRepSequence_shortExact (hπ : π ≠ 0) (i₀ : ι) :
    (principalTraceZeroRepSequence π a b P).ShortExact where
  exact := by
    rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep.{0} (ULift.{0} ℤ) G) (ModuleCat.{0} (ULift.{0} ℤ))),
      ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (principalTraceZeroShift_exact (ι := ι) π a b hπ x).mp hx
  mono_f := (Rep.mono_iff_injective _).2 (principalTraceZeroShift_injective π a b hπ)
  epi_g := (Rep.epi_iff_surjective _).2 (traceZeroMap_surjective p (Ideal.Quotient.factor_surjective _) i₀)

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem principalTraceZeroRepCochains_shortExact (hπ : π ≠ 0) (i₀ : ι)
    (hP : IsLocallyConstant (P : G → GL ι (PrincipalAdicQuotient π (a + b)))) :
    letI : IsDiscreteRep (principalTraceZeroRepSequence π a b P).X₁ :=
      principalLowerAction_isDiscrete π (Nat.le_add_left b a) P hP
    letI : IsDiscreteRep (principalTraceZeroRepSequence π a b P).X₂ := traceZeroRep_isDiscrete P hP
    letI : IsDiscreteRep (principalTraceZeroRepSequence π a b P).X₃ :=
      principalLowerAction_isDiscrete π (Nat.le_add_right a b) P hP
    (cochainsShortComplex (principalTraceZeroRepSequence π a b P)).ShortExact := by
  let : IsDiscreteRep (principalTraceZeroRepSequence π a b P).X₁ :=
    principalLowerAction_isDiscrete π (Nat.le_add_left b a) P hP
  let : IsDiscreteRep (principalTraceZeroRepSequence π a b P).X₂ := traceZeroRep_isDiscrete P hP
  let : IsDiscreteRep (principalTraceZeroRepSequence π a b P).X₃ :=
    principalLowerAction_isDiscrete π (Nat.le_add_right a b) P hP
  exact cochainsShortComplex_shortExact (principalTraceZeroRepSequence_shortExact π a b P hπ i₀)

#print axioms principalTraceZeroRepSequence_shortExact
#print axioms principalTraceZeroRepCochains_shortExact

end LiftingAudit
