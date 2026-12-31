module

public import GlobalProof.Admissibility
public import NewProof.SelmerRamification

@[expose] public section


/-!
# Restricted ramification for the intrinsic set of primes

The quotient construction is imported unchanged from the number field
project. For this construction alone we group the inertia images at all
prolongations of v together. This avoids any choice of an embedding into
a completed algebraic closure. This family is not used for local duality.
-/
noncomputable section
namespace GlobalProof
open NewProof.Selmer
variable {K H : Type} [Field K] [Group H]
local notation "Γ" => Field.absoluteGaloisGroup K

def inertiaImages (v : FinPrime K) : Set Γ :=
  {σ | ∃ w : ValuationSubring (AlgebraicClosure K),
    w.comap (algebraMap K (AlgebraicClosure K)) = v.val ∧
      ∃ g : w.decompositionSubgroup K, g ∈ w.inertiaSubgroup K ∧ g.val = σ}

def family (K : Type) [Field K] :
    Places (Field.absoluteGaloisGroup K) (fun _ : Prime K => Field.absoluteGaloisGroup K) where
  loc _ := MonoidHom.id _
  continuous _ := continuous_id
  inertia
    | .inl v => Subgroup.closure (inertiaImages v)
    | .inr _ => ⊥

variable {S T : Finset (Prime K)} {ρ : Field.absoluteGaloisGroup K →* H} {p : ℕ}

theorem supported_iff :
    (family K).Supported S ρ ↔
      ∀ v : FinPrime K, Sum.inl v ∉ S → Unramified ρ v := by
  constructor
  · intro h v hv w hw g hg
    have hi : (g.val : Γ) ∈ inertiaImages v := ⟨w,hw,g,hg,rfl⟩
    have hc : (g.val : Γ) ∈ Subgroup.closure (inertiaImages v) :=
      Subgroup.subset_closure hi
    exact h (.inl v) hv g.val hc
  · intro h
    rintro (v|w) hv x hx
    · have hker : Subgroup.closure (inertiaImages v) ≤ ρ.ker := by
        rw [Subgroup.closure_le]
        rintro _ ⟨u,hu,g,hg,rfl⟩
        exact h v hv u hu g hg
      exact hker hx
    · change x ∈ (⊥ : Subgroup Γ) at hx
      rw [Subgroup.mem_bot.mp hx, map_one, map_one]

abbrev Restricted (S : Finset (Prime K)) := (family K).group S

theorem Admissible.factor (hs : Admissible p ρ S)
    [TopologicalSpace H] [T1Space H] (hc : Continuous ρ) :
    ∃ f : Restricted S →* H, Continuous f ∧ f.comp ((family K).proj S) = ρ := by
  have hker : IsClosed (ρ.ker : Set Γ) := isClosed_singleton.preimage hc
  have hu : (family K).Supported S ρ := supported_iff.mpr hs.2.2
  exact ⟨(family K).descend S ρ hker hu, (family K).descend_cont S ρ hker hc hu,
    MonoidHom.ext ((family K).descend_proj S ρ hker hu)⟩

theorem Admissible.pullback {ρ' : Restricted S →* H}
    (h : S.Nonempty) (hp : required K p ⊆ (S : Set (Prime K))) :
    Admissible p (ρ'.comp ((family K).proj S)) S := by
  refine ⟨h,hp,supported_iff.mp ?_⟩
  intro v hv x hx
  rw [MonoidHom.comp_apply,(family K).kill S v hv x hx,map_one]

theorem factors_compatible (hST : S ⊆ T)
    (f : Restricted S →* H) (g : Restricted T →* H)
    (hf : f.comp ((family K).proj S) = ρ)
    (hg : g.comp ((family K).proj T) = ρ) :
    f.comp ((family K).forget hST) = g := by
  apply MonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := ((family K).quotient T).surjective y
  exact (DFunLike.congr_fun hf x).trans (DFunLike.congr_fun hg x).symm

#print axioms supported_iff
#print axioms Admissible.factor
#print axioms Admissible.pullback
#print axioms factors_compatible
end GlobalProof
end
