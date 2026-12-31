module

public import NewProof.TemporaryScalarH2
public import NewProof.TemporaryCohomology

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Only the values of the scalar invariants on H² enter the trace
-/
noncomputable section
namespace NewProof.Temporary.PT
open Inertia Moving.Number
variable {G P B L : Type} [Group G] [TopologicalSpace G] [DecidableEq P] [Fintype L]
  {X : Sites G P B} {m : ℕ} {ε : G →* (ZMod m)ˣ} {inv inv' : Invariants X m} {t : L → B}
local notation "A" => ZMod m
local notation "Z" => cycles₃ X ε t

def induced (I : ScalarInvariants X ε) (inv : Invariants X m) : Prop :=
  ∀ r (a : scalarCycles (ε.comp (X.decomp r).subtype)),
    inv r a.val = I r ((scalarBoundaries _).mkQ a)

omit [DecidableEq P] [Fintype L] in
theorem extended_induced [NeZero m] (I : ScalarInvariants X ε) : induced I (extended I) :=
  fun r a => extended_eq I r a.val a.property.1 a.property.2

theorem TraceInputs.class_formula (T : TraceInputs X ε inv t)
    {I : ScalarInvariants X ε} (hI : induced I inv) (z : Z)
    {a : G → G → A} (ha : Fills X (places X t) ε z.val.1 a) :
    T.trace ((boundaries₃ X ε t).mkQ z) =
      ∑ i, I (t i) ((scalarBoundaries _).mkQ
        ⟨restrict₂ X (t i) a + z.val.2 i,local_closed z.property ha i⟩) := by
  rw [T.trace_mk z ha]
  exact Finset.sum_congr rfl (fun i _ => hI (t i)
    ⟨restrict₂ X (t i) a + z.val.2 i,local_closed z.property ha i⟩)

theorem TraceInputs.independent (T : TraceInputs X ε inv t) (T' : TraceInputs X ε inv' t)
    {I : ScalarInvariants X ε} (hI : induced I inv) (hI' : induced I inv') :
    T.trace = T'.trace := by
  apply LinearMap.ext
  intro C
  obtain ⟨z,rfl⟩ := (boundaries₃ X ε t).mkQ_surjective C
  obtain ⟨a,ha⟩ := (show Cone₃ X ε t z.val.1 z.val.2 from z.property).fills T.injection
  rw [T.class_formula hI z ha,T'.class_formula hI' z ha]

#print axioms TraceInputs.class_formula
#print axioms TraceInputs.independent
end NewProof.Temporary.PT
end
