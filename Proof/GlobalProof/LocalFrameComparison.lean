module

public import GlobalProof.Curve
public import NewProof.LocalStandardPresentation
public import NewProof.LocalDegree
public import GroundTheory.LocalFields.SeparableClosure

@[expose] public section


/-!
# Comparison at a chosen prolongation

The comparison with a completion uses a separable closure of the
completion. The algebraic closures are used for the common embedding
only. In positive characteristic they need not be separable closures.
-/
noncomputable section
namespace GlobalProof.FF
open ValuativeRel
variable {K : Type} [Field K]

/-- A topological isomorphism from the local absolute Galois group to
the actual decomposition subgroup, compatible with the field embeddings.
The residue field comparison is only at the base prime. -/
structure LocalComparison (a : Point K) (F E : Type)
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [Algebra F E] [IsSepClosure F E] where
  e : Gal(E/F) ≃* D a
  he : Continuous e
  residue : IsLocalRing.ResidueField a.v.val ≃+* 𝓀[F]
  B : AlgebraicClosure K →+* AlgebraicClosure F
  j : E →ₐ[F] AlgebraicClosure F
  comm : ∀ (g : Gal(E/F)) (x : AlgebraicClosure K) (y : E),
    B x = j y → B ((e g).val x) = j (g y)

namespace LocalComparison
variable {a : Point K} {F E : Type}
    [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [Algebra F E] [IsSepClosure F E] (C : LocalComparison a F E)

theorem continuous_symm : Continuous C.e.symm := by
  have hc : Continuous C.e.toEquiv := C.he
  exact hc.homeoOfEquivCompactToT2.symm.continuous

include C in
theorem norm_eq : norm a.v = Nat.card 𝓀[F] :=
  Nat.card_congr C.residue.toEquiv

#print axioms continuous_symm
#print axioms norm_eq
end LocalComparison
end GlobalProof.FF
end
