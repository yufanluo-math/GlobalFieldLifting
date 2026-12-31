module

public import NewProof.MovingNumberDegree
public import NewProof.SelmerUnifiedLocalCharacter
public import NewProof.SelmerUnifiedBranches

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The same root coordinate at every branch

The scalar invariant in the moving-prime argument is obtained from
the one local Brauer character at the underlying place. Its root
coordinate is induced by the branch's chosen embedding.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NumberField NewProof.Local NewProof.Selmer.Number Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S : Finset (Place K)}

open scoped Classical
variable (O : Orientation K)
local notation "X" => O.sites Ω

open NewProof.Moving.Number NewProof.Temporary.PT
variable {m : ℕ} [NeZero m] {ε : Gal(Ω/K) →* (ZMod m)ˣ} (act : ActsOnRoots ε)
  {ζ : Ω} (hz : IsPrimitiveRoot ζ m) (ν : BrauerInvariant K)

def rootIn (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] :
    AlgebraicClosure K →ₐ[K] Ω :=
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  IsAlgClosed.lift

def branchRoot (t : Branch K Ω) :
    LocalRoot ((X).prime t) (ε.comp ((X).decomp t).subtype) where
  equiv := branchEquiv O t
  continuous := branch_cont O t
  inverse := branch_inv O t
  ξ := branchEmbedding O t ζ
  primitive := hz.map_of_injective (branchEmbedding O t).injective
  action := by
    intro g
    rw [← localHom_unit,← branchMap O t g,act _ _ hz.pow_eq_one,map_pow]
    rfl

def invariants : ScalarInvariants X ε :=
  fun t => (branchRoot O act hz t).invariant ν

theorem invariants_eq (t : Branch K Ω)
    (c : scalarCycles (ε.comp ((X).decomp t).subtype)) :
    embed m (invariants O act hz ν t ((scalarBoundaries _).mkQ c)) =
      ν ((X).prime t) (brauerRead _ ((branchRoot O act hz t).toUnits c)) :=
  (branchRoot O act hz t).invariant_apply ν c

theorem invariants_injective (h : ∀ v, Function.Injective (ν v)) (t : Branch K Ω) :
    Function.Injective (invariants O act hz ν t) :=
  (branchRoot O act hz t).invariant_injective (h _)

#print axioms invariants_eq
end NewProof.Selmer.Unified
