module

public import NewProof.SelmerNumberLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Changing the actual local embeddings

Conjugation by f(v) means composing the embedding with f(v)⁻¹.
This includes both infinite and finite primes. The quotient defining
the global group is independent of those choices.
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField NewProof.Local Standard GroundTheory.ProfCoh
set_option maxRecDepth 9000
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 65000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {S₀ S : Finset (Place K)}
  (u : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)

variable (f : Place K → Gal(Ω/K))


abbrev shiftedFin (v : FinPlace K) : FinEmbedding Ω v :=
  (u v).comp ((f (.inl v))⁻¹).toAlgHom

abbrev shiftedInf (w : InfinitePlace K) : InfEmbedding Ω w :=
  (l w).comp ((f (.inr w))⁻¹).toAlgHom

theorem shifted_loc (v : Place K) (x : GroupAt v) :
    (places (shiftedFin u f) (shiftedInf l f)).loc v x =
      f v * (places u l).loc v x * (f v)⁻¹ := by
  cases v with
  | inl v =>
    have h := decompHom_comp (u v) (f (.inl v))⁻¹ x
    rw [inv_inv] at h
    exact h
  | inr w =>
    have h := decompHom_comp (l w) (f (.inr w))⁻¹ x
    rw [inv_inv] at h
    exact h

variable (a : ∀ v : FinPlace K, FinEmbedding Ω v) (b : ∀ w : InfinitePlace K, InfEmbedding Ω w)

theorem kernel_le (S : Finset (Place K)) : (places a b).kernel S ≤ (places u l).kernel S := by
  apply Places.minimal _ _ (by infer_instance)
  intro v out x hx
  have h : (places u l).loc v x ∈ (places u l).kernel S := by
    rw [← Places.proj_ker,MonoidHom.mem_ker]
    apply Places.kill _ _ _ out
    cases v <;> exact hx
  suffices ∃ g : Gal(Ω/K), (places a b).loc v x = g * (places u l).loc v x * g⁻¹ by
    obtain ⟨g,hg⟩ := this
    rw [hg]
    exact (inferInstance : ((places u l).kernel S).Normal).conj_mem _ h g
  cases v with
  | inl v =>
    obtain ⟨g,hg⟩ := exists_eq_comp_of_normal (u v) (a v)
    refine ⟨g⁻¹,?_⟩
    change atFin (a v) x = _
    rw [hg,inv_inv]
    exact decompHom_comp (u v) g x
  | inr w =>
    obtain ⟨g,hg⟩ := exists_eq_comp_of_normal (l w) (b w)
    refine ⟨g⁻¹,?_⟩
    change atInf (b w) x = _
    rw [hg,inv_inv]
    exact decompHom_comp (l w) g x

theorem kernel_independent (S : Finset (Place K)) : (places a b).kernel S = (places u l).kernel S :=
  le_antisymm (kernel_le u l a b S) (kernel_le a b u l S)

abbrev viaEmbedding (S : Finset (Place K)) (v : S) : GroupAt v.val →* (places u l).group S :=
  ((places u l).proj S).comp ((places a b).loc v.val)

lemma viaEmbedding_cont (S : Finset (Place K)) (v : S) :
    Continuous (viaEmbedding u l a b S v) :=
  ((places u l).quotient S).continuous.comp ((places a b).continuous v.val)

lemma viaEmbedding_shift (S : Finset (Place K)) :
    viaEmbedding u l (shiftedFin u f) (shiftedInf l f) S = place (places u l) S f := by
  funext v
  apply MonoidHom.ext
  intro x
  change (places u l).proj S ((places (shiftedFin u f) (shiftedInf l f)).loc v.val x) = _
  rw [shifted_loc]
  rfl

#print axioms shifted_loc
#print axioms kernel_independent
#print axioms viaEmbedding_shift
end NewProof.Selmer.Number
