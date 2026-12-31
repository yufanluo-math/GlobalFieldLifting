module

public import NewProof.LocalFrames

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Normalization of the chosen tame inertia generators on roots
of a local uniformizer. The same global root is transported by
the actual embedding indexing each branch. -/
noncomputable section
namespace NewProof.Local.Orientation
variable {K : Type} [Field K] [NumberField K]

def NormalizedAt (M : Orientation K) (p m : ℕ) (ζ : AlgebraicClosure K) : Prop :=
  ∀ v : FinPlace K, ¬ Above p v → ∀ j : FinEmbedding (AlgebraicClosure K) v,
    ∃ (a : v.adicCompletion K) (b : AlgebraicClosure (v.adicCompletion K)),
      a ≠ 0 ∧ -WithZero.log (Valued.v a) = 1 ∧
      b^m = algebraMap _ _ a ∧ M.τ v j b = j ζ * b

end NewProof.Local.Orientation
