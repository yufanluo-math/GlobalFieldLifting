module

public import BufferedContinuousLocalLatticeExact433
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-! Identify the manuscript's quotient of the integral lattice with the
actual reduced local functions, over the same local group and coefficient ring. -/
noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
set_option autoImplicit false
variable {O I H : Type} [CommRing O] [IsDomain O] [Fintype I] [DecidableEq I]
  [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O] [TopologicalSpace H]
local notation "T" => principalTraceZero I O


def localMatrixLatticeReduction433 (π : O) (Z : Submodule O (H → principalTraceZero I O)) (a : ℕ) : Z →+ (H → principalTraceZero I (PrincipalAdicQuotient π a)) where
  toFun z g := traceZeroMap (principalAdicMk π a) (z.val g)
  map_zero' := funext fun _ => map_zero _
  map_add' x y := funext fun g => map_add _ (x.val g) (y.val g)

def localMatrixLatticeScaling433 (π : O) (Z : Submodule O (H → principalTraceZero I O)) (a : ℕ) : Z →+ Z where
  toFun z := π^a • z
  map_zero' := smul_zero _
  map_add' := smul_add _

theorem localMatrixLattice_reductionKer433 (π : O) (Z : Submodule O (H → principalTraceZero I O)) (a : ℕ) (hπ : π ≠ 0)
    (isCochain : ∀ (z : H → principalTraceZero I O), z ∈ Z → Continuous z) (sat : ∀ f : H → T, Continuous f → π^a • f ∈ Z → f ∈ Z) :
    (localMatrixLatticeReduction433 π Z a).ker = (localMatrixLatticeScaling433 π Z a).range := by
  ext z
  constructor
  · intro hz
    have zero : ∀ g, traceZeroMap (principalAdicMk π a) (z.val g) = 0 := fun g => congrFun hz g
    choose y hy using fun g => integralLocalTraceZero_divisible433 π a hπ (z.val g) (zero g)
    have eq : z.val = π^a • y := funext hy
    have mem : π^a • y ∈ Z := eq ▸ z.property
    have cont := localTraceZero_continuous_of_smul433 (π^a) (pow_ne_zero _ hπ) y (isCochain _ mem)
    exact ⟨⟨y,sat y cont mem⟩,Subtype.ext eq.symm⟩
  · rintro ⟨v,rfl⟩
    apply funext
    intro g
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change principalAdicMk π a (π^a*(v.val g).val i j) = 0
    have zero : principalAdicMk π a (π^a) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((principalAdic_mem_pow_iff π).mpr (dvd_refl _))
    rw [map_mul,zero,zero_mul]

def localMatrixLattice_quotientEquivValues433 (π : O) (Z : Submodule O (H → principalTraceZero I O)) (a : ℕ) (hπ : π ≠ 0)
    (isCochain : ∀ (z : H → principalTraceZero I O), z ∈ Z → Continuous z) (sat : ∀ f : H → T, Continuous f → π^a • f ∈ Z → f ∈ Z) :
    (Z ⧸ (localMatrixLatticeScaling433 π Z a).range) ≃+ (localMatrixLatticeReduction433 π Z a).range :=
  (QuotientAddGroup.quotientAddEquivOfEq (localMatrixLattice_reductionKer433 π Z a hπ isCochain sat).symm).trans
    (QuotientAddGroup.quotientKerEquivRange (localMatrixLatticeReduction433 π Z a))

#print axioms localMatrixLattice_reductionKer433
#print axioms localMatrixLattice_quotientEquivValues433
end LiftingAudit
end
