module

public import Unconditional.GlobalCochainTwists
public import Unconditional.EulerPic

@[expose] public section


/-!
# The kernel of inflation in degree two

Over a global function field K of characteristic different from p
containing the p-th roots of unity, and for any nonempty finite set S,
we prove

    |ker(H²(G_{K,S},ℤ/p) → H²(G_K,ℤ/p))| · p^|S| ≤ |H¹(G_{K,S},ℤ/p)|.

Only the finiteness of H¹ is needed for this cardinality comparison.
The kernel is itself proved finite. The argument uses neither global
duality nor a local-to-global principle for the Brauer group.
-/
noncomputable section
namespace GlobalProof.FF.Kummer
open NewProof NewProof.Selmer GroundTheory.FunctionField
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500
set_option synthInstance.maxHeartbeats 130000
set_option Elab.async false

variable {K : Type} [Field K] {R : Type} [CommRing R]
  {p : ℕ} [Fact p.Prime] (M : Frame K) (c : Cross K p) {ζ : K} (hz : IsPrimitiveRoot ζ p)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) K] [FunctionField k K]
  {S : Finset (FinPrime K)} (ns : S.Nonempty)
  (A : Action R ((places K).group S)) (tr : ∀ g m, A.act g m = m)
  (e : A.M ≃+ ZMod p) [Finite A.H1]

include M c hz k ns tr e

theorem finite_batch {α : Type} [Finite α] (x : α → A.H2)
    (inj : Function.Injective x)
    (kill : ∀ a, A.res2 ((places K).proj S) ((places K).quotient S).continuous (x a) = 0) :
    Nat.card α * p^S.card ≤ Nat.card A.H1 := by
  letI : Algebra k K := ((algebraMap (RatFunc k) K).comp (algebraMap k (RatFunc k))).toAlgebra
  letI : IsScalarTower k (RatFunc k) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsFunctionField k K := functionField_model k
  letI : Finite (Pic0 k K) := EulerGrowth.pic_finite k K
  choose f lc hf using fun a => realize A tr (x a) (kill a)
  obtain ⟨T,st,q⟩ := common_support k S f lc
  exact twist_count M c hz k A tr e x inj f lc hf q ns st

theorem subkernel_bound {α : Type} (x : α → A.H2) (inj : Function.Injective x)
    (kill : ∀ a, A.res2 ((places K).proj S) ((places K).quotient S).continuous (x a) = 0) :
    Finite α ∧ Nat.card α * p^S.card ≤ Nat.card A.H1 := by
  haveI : Finite α := by
    by_contra h
    letI : Infinite α := ⟨h⟩
    let i (a : Fin (Nat.card A.H1 + 1)) := Infinite.natEmbedding α a.val
    have hi : Function.Injective i := (Infinite.natEmbedding α).injective.comp Fin.val_injective
    have hb := finite_batch M c hz k ns A tr e (x ∘ i) (inj.comp hi) (fun a => kill (i a))
    rw [Nat.card_fin] at hb
    have hn := (Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos S.card)).trans hb
    omega
  exact ⟨inferInstance,finite_batch M c hz k ns A tr e x inj kill⟩

theorem inflation_bound :
    Finite (A.res2 ((places K).proj S) ((places K).quotient S).continuous).ker ∧
    Nat.card (A.res2 ((places K).proj S) ((places K).quotient S).continuous).ker * p^S.card ≤
      Nat.card A.H1 :=
  subkernel_bound M c hz k ns A tr e
    (fun a : (A.res2 ((places K).proj S) ((places K).quotient S).continuous).ker => a.val)
    Subtype.val_injective (fun a => a.property)

#print axioms inflation_bound
end GlobalProof.FF.Kummer
end
