module

public import NewProof.LocalPlaceNorm
public import NewProof.LocalTransport
public import NewProof.LocalInjection

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! The local presentation supplies the concrete arithmetic inputs
at the finite branches of a number field, including every shifted
choice of Frobenius. -/
noncomputable section
namespace NewProof.Local
open NumberField IsDedekindDomain GroundTheory.ProfCoh

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p : ℕ}

namespace Orientation
variable (M : Orientation K)


def finiteEquiv (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ) :
    FinGroup v ≃* (M.sites Ω).decomp (.finite v i z) :=
  identify (atFin i) (atFin_injective i) rfl

theorem continuous_finiteEquiv (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ) :
    Continuous (M.finiteEquiv v i z) :=
  (continuous_decompHom (Kv := v.adicCompletion K) i).subtype_mk _

theorem continuous_finiteEquiv_symm (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ) :
    Continuous (M.finiteEquiv v i z).symm := by
  let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
  exact continuous_identify_symm (atFin_injective i) (continuous_decompHom i) rfl

theorem finiteEquiv_inertia (v : FinPlace K) (i : FinEmbedding Ω v) (z : ℤ) (x : FinGroup v) :
    (M.finiteEquiv v i z x).val ∈ (M.sites Ω).inertia (.finite v i z) ↔ x ∈ finInertia v := by
  change atFin i x ∈ (finInertia v).map (atFin i) ↔ _
  constructor
  · rintro ⟨y,hy,h⟩
    exact (atFin_injective i h) ▸ hy
  · exact fun hx => ⟨x,hx,rfl⟩

theorem free (S : Finset (Place K)) (hall : ∀ w : InfinitePlace K, Sum.inr w ∈ S)
    (b : Branch K Ω) (hb : (M.sites Ω).prime b ∉ S) : Inertia.UnramifiedFree (M.sites Ω) b := by
  cases b with
  | infinite w j => exact (hb (hall w)).elim
  | finite v i z =>
    exact transportFree (M.sites Ω) (.finite v i z) (M.finiteEquiv v i z)
      (M.continuous_finiteEquiv v i z) (M.continuous_finiteEquiv_symm v i z)
      (M.finiteEquiv_inertia v i z) rfl (M.unramified v i z)

def Presentations (M : Orientation K) (p : ℕ) :=
  ∀ v : FinPlace K, ¬ Above p v → ∀ j : FinEmbedding (AlgebraicClosure K) v,
    Presentation (finInertia v) (M.φ v) (M.τ v j) (placeNorm (.inl v))

variable {M} [Fact p.Prime] (D : Presentations M p) {S : Finset (Place K)}
  (hs : ContainsRequired p S)

def primeData (D : Presentations M p) (hs : ContainsRequired p S)
    (b : Branch K Ω) (hb : (M.sites Ω).prime b ∉ S) :
    Mixed.PrimeData (M.sites Ω) b p (placeNorm ((M.sites Ω).prime b)) := by
  cases b with
  | infinite w j => exact (hb (hs.2 w)).elim
  | finite v i z =>
    have hv : ¬ Above p v := fun h => hb (hs.1 v h)
    have u : Unramified (finInertia v) (M.φ v) := by
      simpa only [frob,zpow_zero,mul_one] using M.unramified v i 0
    exact transportPrime (M.sites Ω) (.finite v i z) ((D v hv (origin v i)).shifted u z)
      (norm_coprime v hv) (D v hv (origin v i)).wild (M.finiteEquiv v i z)
      (M.continuous_finiteEquiv v i z) (M.continuous_finiteEquiv_symm v i z)
      (M.finiteEquiv_inertia v i z) rfl rfl

include D hs in
theorem inertia_facts : Moving.InertiaFacts (M.sites Ω) p S := by
  refine ⟨M.inertia_conj,?_⟩
  intro b hb H _ f hf hm k hk ht
  cases b with
  | infinite w j => exact (hb (hs.2 w)).elim
  | finite v i z =>
    have hv : ¬ Above p v := fun h => hb (hs.1 v h)
    have mem (a : FinGroup v) (ha : a ∈ finInertia v) :
        atFin i a ∈ (M.sites Ω).inertia (.finite v i z) := ⟨a,ha,rfl⟩
    have gen := (D v hv (origin v i)).p_generator (norm_coprime v hv) (f ∘ atFin i)
      (hf.comp_continuous (continuous_decompHom i))
      (fun a ha b hb => by
        simp only [Function.comp_apply,map_mul]
        exact hm _ (mem a ha) _ (mem b hb)) k (fun a ha => hk _ (mem a ha)) ht
    rintro _ ⟨a,ha,rfl⟩
    exact gen a ha

include D hs in
theorem tame_relation (b : Branch K Ω) (hb : (M.sites Ω).prime b ∉ S) :
    Moving.TameRelation (M.sites Ω) p b (placeNorm ((M.sites Ω).prime b)) := by
  cases b with
  | infinite w j => exact (hb (hs.2 w)).elim
  | finite v i z =>
    have hv : ¬ Above p v := fun h => hb (hs.1 v h)
    intro H _ _ hH f hf
    exact (D v hv (origin v i)).relation_in_p_group (norm_coprime v hv) hH
      (f.comp (M.finiteEquiv v i z).toMonoidHom)
      (hf.comp_continuous (M.continuous_finiteEquiv v i z)) z

#print axioms primeData
#print axioms inertia_facts
#print axioms tame_relation

end Orientation
end NewProof.Local
