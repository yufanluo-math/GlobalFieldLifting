module

public import NewProof.SelmerPlaces
public import NewProof.LocalCombined

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Inertia outside the final support for every embedding
-/
noncomputable section
namespace NewProof.Selmer.Number
open NumberField IsDedekindDomain GroundTheory.ProfCoh NewProof.Local
set_option maxRecDepth 8000
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 55000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

variable (j : ∀ v : FinPlace K, FinEmbedding Ω v) (l : ∀ w : InfinitePlace K, InfEmbedding Ω w)
  (M : Orientation K)
variable {H : Type} [Group H] {ρ : Gal(Ω/K) →* H} {S : Finset (Place K)}

theorem supported (h : (places j l).Supported S ρ) : (M.sites Ω).Supported S ρ := by
  rintro (⟨v,i,z⟩|⟨w,i⟩) hv x hx
  · obtain ⟨g,rfl⟩ := exists_eq_comp_of_normal (j v) i
    obtain ⟨y,hy,rfl⟩ := hx
    have he : ρ (atFin (j v) y) = 1 := h (.inl v) hv y hy
    change ρ (atFin ((j v).comp g.toAlgHom) y) = 1
    rw [show atFin ((j v).comp g.toAlgHom) y = g⁻¹ * atFin (j v) y * g from
      decompHom_comp (j v) g y,map_mul,map_mul,map_inv,he,mul_one,inv_mul_cancel]
  · obtain ⟨g,rfl⟩ := exists_eq_comp_of_normal (l w) i
    obtain ⟨y,rfl⟩ := hx
    have he : ρ (atInf (l w) y) = 1 := h (.inr w) hv y trivial
    change ρ (atInf ((l w).comp g.toAlgHom) y) = 1
    rw [show atInf ((l w).comp g.toAlgHom) y = g⁻¹ * atInf (l w) y * g from
      decompHom_comp (l w) g y,map_mul,map_mul,map_inv,he,mul_one,inv_mul_cancel]

theorem finite_ramification (h : (M.sites Ω).Supported S ρ) : (ramification j ρ).Finite := by
  refine (S.finite_toSet.preimage (f := Sum.inl) Sum.inl_injective.injOn).subset ?_
  intro v hv
  by_contra he
  apply hv
  intro x hx
  exact h (Branch.finite v (j v) 0) he _ ⟨x,hx,rfl⟩

#print axioms supported
#print axioms finite_ramification
end NewProof.Selmer.Number
