module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.SelmerPlaces
public import NewProof.SelmerFrobenius
public import NewProof.LocalCyclotomic
public import NewProof.Chebotarev

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Number field Frobenius and primary tame data

The local cyclotomic equality and the change from a Chebotarev
branch to the chosen local embedding are proved here.
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField IsDedekindDomain GroundTheory.ProfCoh NewProof.Local
set_option maxRecDepth 8000
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 55000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

variable {p : ℕ} [Fact p.Prime] {S₀ : Finset (Place K)}
  {M : Orientation K}

structure PrimaryData (M : Orientation K) (p : ℕ) where
  P : ∀ v : FinPlace K, ¬ Above p v → Subgroup (FinGroup v)
  normal : ∀ v h, (P v h).Normal
  prime : ∀ v h, ProPrimeTo (P v h) p
  tame : ∀ v h, PrimaryTame (P v h) (M.φ v) (M.τ v IsAlgClosed.lift) p (placeNorm (.inl v))
  inertia : ∀ v h, finInertia v =
    (Subgroup.closure (insert (M.τ v IsAlgClosed.lift) ((P v h) : Set (FinGroup v)))).topologicalClosure

variable (j : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
  (D : PrimaryData M p) (req : ContainsRequired p S₀)

def model : ∀ v ∉ S₀, Selmer.Presentation ((places j l).inertia v) p (placeNorm v)
  | .inl v, h =>
    let hn : ¬ Above p v := fun e => h (req.1 v e)
    ⟨M.φ v,M.τ v IsAlgClosed.lift,D.P v hn,D.normal v hn,D.prime v hn,D.tame v hn,D.inertia v hn⟩
  | .inr w, h => (h (req.2 w)).elim

def arithmetic (cheb : Chebotarev (M.sites Ω)) :
    (places j l).Arithmetic S₀ (cyclotomic K Ω p) where
  norm := placeNorm
  model := model j l D req
  norm_eq := by
    rintro (v|w) hv
    · change (cyclotomic K Ω p (atFin (j v) (M.φ v))).val = _
      have e := cyclotomic_frob (p := p) M v (fun h => hv (req.1 v h)) (j v) 0
      rw [Orientation.frob,zpow_zero,mul_one] at e
      exact e
    · exact (hv (req.2 w)).elim
  chebotarev := by
    intro S sub E _ _ f lc x
    obtain ⟨b,hb,un,he⟩ := cheb E f lc x S
    cases b with
    | infinite w i => exact (hb (sub (req.2 w))).elim
    | finite v i z =>
      have ht : f (atFin i (M.tame v i)) = 1 := un _ ⟨_,M.mem v (origin v i),rfl⟩
      change f (atFin i (M.frob v i z)) = _ at he
      rw [Orientation.frob,map_mul,map_mul,map_zpow,map_zpow,ht,one_zpow,mul_one] at he
      obtain ⟨g,rfl⟩ := exists_eq_comp_of_normal (j v) i
      refine ⟨.inl v,hb,g⁻¹,?_⟩
      change f (g⁻¹ * atFin (j v) (M.φ v) * (g⁻¹)⁻¹) = _
      rw [inv_inv,← decompHom_comp (j v) g (M.φ v)]
      exact he

#print axioms arithmetic
end NewProof.Selmer.Number
