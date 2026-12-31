module

public import NewProof.SelmerUnifiedPlaces
public import NewProof.LocalPrimeData
public import NewProof.TemporaryConeInflation

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Branch presentations of all local groups

The finite and infinite cases both use the injectivity theorem for
the local decomposition homomorphism. Each shifted Frobenius has the
same underlying embedding and decomposition group.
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

open GroundTheory.ProfCoh

def branchEmbedding : ∀ t : Branch K Ω, Ω →ₐ[K] ClosureAt ((X).prime t)
  | .finite _ i _ => i
  | .infinite _ i => i

def branchEquiv : ∀ t : Branch K Ω, GroupAt ((X).prime t) ≃* (X).decomp t
  | .finite v i z => O.finiteEquiv v i z
  | .infinite _ i => identify (atInf i) (atInf_injective i) rfl

theorem branchMap (t : Branch K Ω) (g : GroupAt ((X).prime t)) :
    (branchEquiv O t g).val = localHom ((X).prime t) (branchEmbedding O t) g := by
  cases t <;> rfl

theorem branch_cont (t : Branch K Ω) : Continuous (branchEquiv O t) := by
  cases t with
  | finite v i z => exact O.continuous_finiteEquiv v i z
  | infinite w i => exact (continuous_decompHom (Kv := w.Completion) i).subtype_mk _

theorem branch_inv (t : Branch K Ω) : Continuous (branchEquiv O t).symm := by
  cases t with
  | finite v i z => exact O.continuous_finiteEquiv_symm v i z
  | infinite w i =>
    let : CharZero w.Completion := Algebra.charZero_of_charZero K _
    exact continuous_identify_symm (atInf_injective i) (continuous_decompHom i) rfl

open NewProof.Temporary.PT.ByInertia

variable (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
  {I : Type} [Fintype I] (t : I → Branch K Ω)

def branches (h : (X).Distinct t) :
    Presentation u l (Inertia.places X t)
      (placeMap X t ((places u l).proj (Inertia.places X t))) where
  site i := (X).prime (t i)
  distinct := h
  cover v := by simp only [Inertia.places,Finset.mem_image,Finset.mem_univ,true_and,
    Function.comp_apply]
  embedding i := branchEmbedding O (t i)
  equiv i := branchEquiv O (t i)
  continuous i := branch_cont O (t i)
  inverse i := branch_inv O (t i)
  induced i g := congrArg ((places u l).proj _) (branchMap O (t i) g)

#print axioms branches
end NewProof.Selmer.Unified
