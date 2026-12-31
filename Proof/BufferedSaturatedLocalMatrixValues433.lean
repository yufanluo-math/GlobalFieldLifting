module

public import TraceZeroCoefficientExact

@[expose] public section


/-! Principal-adic exactness in the literal space of local matrix-valued
functions. The submodule is fixed at all widths and all scalar divisions
are performed in the original integral trace-zero matrices. -/
noncomputable section
namespace LiftingAudit
open Matrix
set_option Elab.async false
variable {O I H : Type} [CommRing O] [IsDomain O] [Fintype I] [DecidableEq I]
  (π : O) (Z : Submodule O (H → principalTraceZero I O))

def localMatrixLatticeValues433 (w : ℕ) : Set (H → principalTraceZero I (PrincipalAdicQuotient π w)) :=
  Set.range (fun z : Z => fun g => traceZeroMap (principalAdicMk π w) (z.val g))

local notation "T" => principalTraceZero I O
local notation "red" w:arg => traceZeroMap (ι := I) (principalAdicMk π w)
local notation "level" w:arg => localMatrixLatticeValues433 π Z w

theorem integralLocalTraceZero_divisible433 (w : ℕ) (hπ : π ≠ 0) (x : T)
    (hx : (red w) x = 0) : ∃ y : T, x = π^w • y := by
  have entries (i j : I) : π^w ∣ x.val i j :=
    (principalAdic_mem_pow_iff π).mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (congrArg (fun v : principalTraceZero I (PrincipalAdicQuotient π w) => v.val i j) hx))
  choose a ha using entries
  let A : Matrix I I O := Matrix.of a
  have eq : x.val = π^w • A := Matrix.ext ha
  have zero : π^w * A.trace = 0 := by
    have tr := x.property
    change x.val.trace = 0 at tr
    rwa [eq, Matrix.trace_smul, smul_eq_mul] at tr
  exact ⟨⟨A, (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ hπ)⟩, Subtype.ext eq⟩

omit [IsDomain O] in
private theorem localMatrixLattice_shift_value433 (a b : ℕ) (x : T) :
    principalTraceZeroShift π a b ((red b) x) = (red (a+b)) (π^a • x) := by
  apply Subtype.ext
  exact Matrix.ext fun i j => principalAdicShift_mk π a b (x.val i j)

theorem localMatrixLattice_exact433 (a b : ℕ) (hπ : π ≠ 0)
    (sat : ∀ f : H → T, π^a • f ∈ Z → f ∈ Z) :
    let shift := fun (f : H → principalTraceZero I (PrincipalAdicQuotient π b)) g =>
      principalTraceZeroShift π a b (f g)
    let drop := fun (f : H → principalTraceZero I (PrincipalAdicQuotient π (a+b))) g =>
      traceZeroMap (principalAdicReduce π (Nat.le_add_right a b)) (f g)
    Function.Injective shift ∧ shift '' (level b) ⊆ level (a+b) ∧
    drop '' (level (a+b)) = level a ∧
    ∀ f ∈ level (a+b), drop f = 0 ↔ ∃ g ∈ level b, shift g = f := by
  dsimp only
  refine ⟨fun f g eq => funext fun x => principalTraceZeroShift_injective π a b hπ (congrFun eq x), ?_, ?_, ?_⟩
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨π^a • z, funext fun x => (localMatrixLattice_shift_value433 π a b (z.val x)).symm⟩
  · ext f
    constructor
    · rintro ⟨_,⟨z,rfl⟩,rfl⟩
      exact ⟨z,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,⟨z,rfl⟩,rfl⟩
  · rintro _ ⟨z,rfl⟩
    constructor
    · intro zero
      have atZero (g : H) : (red a) (z.val g) = 0 := congrFun zero g
      choose y hy using fun g => integralLocalTraceZero_divisible433 π a hπ (z.val g) (atZero g)
      have eq : z.val = π^a • y := funext hy
      let lift : Z := ⟨y, sat y (eq ▸ z.property)⟩
      refine ⟨_,⟨lift,rfl⟩,funext fun g => ?_⟩
      exact (localMatrixLattice_shift_value433 π a b (y g)).trans (congrArg (red (a+b)) (hy g).symm)
    · rintro ⟨g,_,eq⟩
      funext x
      exact (principalTraceZeroShift_exact π a b hπ _).mpr ⟨g x,congrFun eq x⟩
#print axioms integralLocalTraceZero_divisible433
#print axioms localMatrixLattice_exact433
end LiftingAudit
end
