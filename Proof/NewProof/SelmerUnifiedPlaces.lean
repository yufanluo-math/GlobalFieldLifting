module

public import NewProof.SelmerRootSequence

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Embeddings and local presentations in the arithmetic duality theorems

A place can be represented by a local absolute group or by any
continuously isomorphic presentation of that same group. The map
into the global quotient must be induced by the chosen embedding.
The indexing set covers the support exactly once.
-/
noncomputable section
namespace NewProof.Selmer.Unified
open NumberField NewProof.Local NewProof.Selmer.Number Standard
set_option maxRecDepth 9000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 80000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S : Finset (Place K)}

variable (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
  {I : Type} {L : I → Type} [∀ i, Group (L i)] [∀ i, TopologicalSpace (L i)]
local notation "Y" => places u l


def localHom : ∀ v : Place K, (Ω →ₐ[K] ClosureAt v) → GroupAt v →* Gal(Ω/K)
  | .inl _, a => atFin a
  | .inr _, a => atInf a

lemma localHom_apply (v : Place K) (g : GroupAt v) :
    localHom v (embeddingAt u l v) g = (places u l).loc v g := by
  cases v <;> rfl

lemma localHom_unit (v : Place K) (a : Ω →ₐ[K] ClosureAt v) (g : GroupAt v) (x : Ω) :
    a (localHom v a g x) = autAt v g (a x) := by
  cases v with
  | inl v => exact GroundTheory.ProfCoh.decompHom_apply (show FinEmbedding Ω v from a) g x
  | inr w => exact GroundTheory.ProfCoh.decompHom_apply (show InfEmbedding Ω w from a) g x

structure Presentation (S : Finset (Place K)) (loc : ∀ i, L i →* (Y).group S) where
  site : I → Place K
  distinct : Function.Injective site
  cover : ∀ v, v ∈ S ↔ ∃ i, site i = v
  embedding : ∀ i, Ω →ₐ[K] ClosureAt (site i)
  equiv : ∀ i, GroupAt (site i) ≃* L i
  continuous : ∀ i, Continuous (equiv i)
  inverse : ∀ i, Continuous (equiv i).symm
  induced : ∀ i g, loc i (equiv i g) = (Y).proj S (localHom (site i) (embedding i) g)

variable (a : ∀ v : FinPlace K, FinEmbedding Ω v) (b : ∀ w : InfinitePlace K, InfEmbedding Ω w)

def ordinary (S : Finset (Place K)) :
    Presentation u l S (viaEmbedding u l a b S) where
  site v := v.val
  distinct := Subtype.val_injective
  cover v := ⟨fun h => ⟨⟨v,h⟩,rfl⟩,by rintro ⟨w,rfl⟩; exact w.property⟩
  embedding v := embeddingAt a b v.val
  equiv v := MulEquiv.refl _
  continuous _ := continuous_id
  inverse _ := continuous_id
  induced v g := congrArg ((Y).proj S) (localHom_apply a b v.val g).symm

#print axioms ordinary
end NewProof.Selmer.Unified
