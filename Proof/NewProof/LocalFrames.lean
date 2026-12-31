module

public import NewProof.LocalDegree
public import NewProof.Sites

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! A concrete set of places, prolongations and Frobenius choices for
a number field. Infinite primes have full decomposition and inertia
subgroups here, and will always be included in the original support.
The finite inertia subgroup is the kernel of the actual degree map. -/
noncomputable section
namespace NewProof.Local
open NumberField IsDedekindDomain GroundTheory.ProfCoh GroundTheory.LocalField

abbrev Place (K : Type) [Field K] [NumberField K] := FinPlace K ⊕ InfinitePlace K

inductive Branch (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  | finite (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ)
  | infinite (w : InfinitePlace K) (j : InfEmbedding Ω w)

structure Orientation (K : Type) [Field K] [NumberField K] where
  φ : ∀ v : FinPlace K, FinGroup v
  τ : ∀ v : FinPlace K, FinEmbedding (AlgebraicClosure K) v → FinGroup v
  degree : ∀ v, finDegree v (φ v) = Multiplicative.ofAdd 1
  mem : ∀ v j, τ v j ∈ finInertia v

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

abbrev origin (v : FinPlace K) (i : FinEmbedding Ω v) : FinEmbedding (AlgebraicClosure K) v :=
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  i.comp (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] Ω)

namespace Orientation
variable (M : Orientation K)

abbrev tame (v : FinPlace K) (i : FinEmbedding Ω v) := M.τ v (origin v i)

def frob (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ) := M.φ v * M.tame v i ^ z

theorem frob_degree (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ) :
    finDegree v (M.frob v i z) = Multiplicative.ofAdd 1 := by
  rw [frob,map_mul,map_zpow,M.degree,show finDegree v (M.tame v i) = 1 from M.mem v (origin v i),one_zpow,mul_one]

theorem unramified (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ) :
    Unramified (finInertia v) (M.frob v i z) := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  exact unramified_of_degree (finDegree v) continuous_unramifiedDegree _ (M.frob_degree v i z)

def sites (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] :
    Sites Gal(Ω/K) (Place K) (Branch K Ω) where
  prime
    | .finite v _ _ => .inl v
    | .infinite w _ => .inr w
  decomp
    | .finite _ i _ => (atFin i).range
    | .infinite _ j => (atInf j).range
  inertia
    | .finite v i _ => (finInertia v).map (atFin i)
    | .infinite _ j => (atInf j).range
  φ
    | .finite v i z => atFin i (M.frob v i z)
    | .infinite _ _ => 1
  τ
    | .finite v i _ => atFin i (M.tame v i)
    | .infinite _ _ => 1
  ile := by
    rintro (⟨v,i,z⟩|⟨w,j⟩)
    · rintro _ ⟨x,_,rfl⟩
      exact ⟨x,rfl⟩
    · exact le_rfl
  φmem := by
    rintro (⟨v,i,z⟩|⟨w,j⟩)
    · exact ⟨M.frob v i z,rfl⟩
    · exact (atInf j).range.one_mem
  τmem := by
    rintro (⟨v,i,z⟩|⟨w,j⟩)
    · exact ⟨_,M.mem v (origin v i),rfl⟩
    · exact (atInf j).range.one_mem
  shift
    | .finite v i z,k => .finite v i (z+k)
    | .infinite w j,_ => .infinite w j
  shift_prime := by intro b z; cases b <;> rfl
  shift_decomp := by intro b z; cases b <;> rfl
  shift_inertia := by intro b z; cases b <;> rfl
  shift_φ := by
    rintro (⟨v,i,z⟩|⟨w,j⟩) k
    · change atFin i (M.frob v i (z+k)) = atFin i (M.frob v i z) * atFin i (M.tame v i) ^ k
      rw [← map_zpow,← map_mul,frob,frob,zpow_add,mul_assoc]
    · exact (by simp)
  shift_τ := by intro b z; cases b <;> rfl

theorem cover : Function.Surjective (M.sites Ω).prime := by
  rintro (v|w)
  · exact ⟨Branch.finite v IsAlgClosed.lift 0,rfl⟩
  · exact ⟨Branch.infinite w IsAlgClosed.lift,rfl⟩

theorem inertia_conj (r t : Branch K Ω) (he : (M.sites Ω).prime t = (M.sites Ω).prime r)
    (g : Gal(Ω/K)) (hg : g ∈ (M.sites Ω).inertia t) :
    ∃ x h, h ∈ (M.sites Ω).inertia r ∧ g = x*h*x⁻¹ := by
  cases r <;> cases t
  case finite.finite v i z v' i' z' =>
    obtain rfl : v' = v := Sum.inl.inj he
    obtain ⟨x,rfl⟩ := exists_eq_comp_of_normal i i'
    obtain ⟨u,hu,rfl⟩ := hg
    exact ⟨x⁻¹,atFin i u,⟨u,hu,rfl⟩, by rw [inv_inv]; exact decompHom_comp i x u⟩
  case infinite.infinite w j w' j' =>
    obtain rfl : w' = w := Sum.inr.inj he
    obtain ⟨x,rfl⟩ := exists_eq_comp_of_normal j j'
    obtain ⟨u,rfl⟩ := hg
    exact ⟨x⁻¹,atInf j u,⟨u,rfl⟩,by rw [inv_inv]; exact decompHom_comp j x u⟩
  all_goals cases he

end Orientation
end NewProof.Local
