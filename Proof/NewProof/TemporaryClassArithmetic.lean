module

public import NewProof.TemporaryOriented
public import NewProof.TemporaryClassTrace
public import NewProof.TemporaryCyclicClass

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Arithmetic inputs on cohomology groups

The inputs are supplied for the genuine local and global groups and
the cyclotomic action on roots of unity of p-power order. The auxiliary
extension of the local invariant from H² to arbitrary two-cochains is
constructed internally. Its restriction to every term of the compact
trace is proved in PT.TraceInputs.class_formula.
-/
noncomputable section
namespace NewProof.Temporary
open Local Moving.Number PT
open scoped Classical
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p : ℕ} [Fact p.Prime]

def CohomologicalLaws (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsAlgClosure K Ω] (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (M : Orientation K) (m : ℕ) [NeZero m] (ε : Gal(Ω/K) →* (ZMod m)ˣ)
    (ζ : AlgebraicClosure K), (∃ r : ℕ, 0 < r ∧ m = p^r) →
    IsLocallyConstant ε → ActsOnRoots ε → IsPrimitiveRoot ζ m →
      ∃ I : ScalarInvariants (M.sites Ω) ε,
        Brauer (M.sites Ω) ε I ∧ Cyclic M p ζ I ∧
        ∀ S : Finset (Local.Place K), ContainsRequired p S →
          Cohomology (M.sites Ω) S ε (extended I)

theorem CohomologicalLaws.classField (H : CohomologicalLaws K Ω p) : ClassFieldLaws K Ω p := by
  intro M m _ ε ζ hm lc act hz
  obtain ⟨I,hb,hc,h⟩ := H M m ε ζ hm lc act hz
  exact ⟨extended I,hb.law,hc.law act hz,h⟩

theorem CohomologicalLaws.oriented (H : CohomologicalLaws K Ω p) :
    ∃ (M : Orientation K) (D : M.Presentations p),
      (∀ v h j, (D v h j).W.Normal) ∧ NumberLaws M Ω p :=
  Temporary.oriented H.classField

#print axioms CohomologicalLaws.classField
#print axioms CohomologicalLaws.oriented
end NewProof.Temporary
end
