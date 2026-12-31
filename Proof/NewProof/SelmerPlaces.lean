module

public import NewProof.LocalFrames
public import NewProof.SelmerRamification

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# The local absolute groups of a number field

Finite inertia is the kernel of the profinite degree map.
The chosen embeddings are independent of the auxiliary branches
used in the earlier lifting argument.
-/

noncomputable section
namespace NewProof.Selmer.Number
open NumberField IsDedekindDomain GroundTheory.ProfCoh NewProof.Local
set_option maxRecDepth 8000
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 55000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

def GroupAt : Place K → Type
  | .inl v => FinGroup v
  | .inr w => InfGroup w

instance : ∀ v : Place K, Group (GroupAt v)
  | .inl v => inferInstanceAs (Group (FinGroup v))
  | .inr w => inferInstanceAs (Group (InfGroup w))

instance : ∀ v : Place K, TopologicalSpace (GroupAt v)
  | .inl v => inferInstanceAs (TopologicalSpace (FinGroup v))
  | .inr w => inferInstanceAs (TopologicalSpace (InfGroup w))

instance : ∀ v : Place K, IsTopologicalGroup (GroupAt v)
  | .inl v => inferInstanceAs (IsTopologicalGroup (FinGroup v))
  | .inr w => inferInstanceAs (IsTopologicalGroup (InfGroup w))

variable (j : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
  (M : Orientation K)

def places : Places Gal(Ω/K) (GroupAt (K := K)) where
  loc
    | .inl v => atFin (j v)
    | .inr w => atInf (l w)
  continuous := by
    rintro (v|w)
    · exact continuous_decompHom (j v)
    · exact continuous_decompHom (l w)
  inertia
    | .inl v => finInertia v
    | .inr _ => ⊤

lemma outside (S₀ : Finset (Place K)) :
    ∀ v ∉ S₀, ∀ x ∈ (places j l).inertia v, ∃ b, (M.sites Ω).prime b = v ∧
      ∃ g, g * (places j l).loc v x * g⁻¹ ∈ (M.sites Ω).inertia b := by
  rintro (v|w) _ x hx
  · refine ⟨Branch.finite v (j v) 0,rfl,1,?_⟩
    rw [one_mul,inv_one,mul_one]
    exact ⟨x,hx,rfl⟩
  · refine ⟨Branch.infinite w (l w),rfl,1,?_⟩
    rw [one_mul,inv_one,mul_one]
    exact ⟨x,rfl⟩

lemma maps :
    ∀ b, ∃ g, ∃ f : GroupAt ((M.sites Ω).prime b) →* (M.sites Ω).decomp b,
      Function.Surjective f ∧ Continuous f ∧ ∀ x, (f x).val =
        g * (places j l).loc ((M.sites Ω).prime b) x * g⁻¹ := by
  rintro (⟨v,i,z⟩|⟨w,i⟩)
  · obtain ⟨g,rfl⟩ := exists_eq_comp_of_normal (j v) i
    let f := atFin ((j v).comp g.toAlgHom)
    refine ⟨g⁻¹,f.rangeRestrict,f.rangeRestrict_surjective,?_,?_⟩
    · exact (continuous_decompHom (Kv := v.adicCompletion K) _).subtype_mk _
    · intro x
      rw [inv_inv]
      exact decompHom_comp (j v) g x
  · obtain ⟨g,rfl⟩ := exists_eq_comp_of_normal (l w) i
    let f := atInf ((l w).comp g.toAlgHom)
    refine ⟨g⁻¹,f.rangeRestrict,f.rangeRestrict_surjective,?_,?_⟩
    · exact (continuous_decompHom (Kv := w.Completion) _).subtype_mk _
    · intro x
      rw [inv_inv]
      exact decompHom_comp (l w) g x

#print axioms places
#print axioms outside
#print axioms maps
end NewProof.Selmer.Number
